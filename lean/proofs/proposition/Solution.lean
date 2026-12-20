import Target

def A398589.legal (k t x : ℕ) (h : ℕ → ℕ) : Prop :=
  k ≤ x ∧ ∀ s, s < t → h s = x → s + x < t

noncomputable def A398589.rowStep (k t : ℕ) (rec : (m : ℕ) → m < t → ℕ) : ℕ := by
  classical
  letI : DecidablePred (fun x => A398589.legal k t x
      (fun s => if hs : s < t then rec s hs else 0)) := fun _ => by
    unfold A398589.legal
    infer_instance
  exact
    if ht : t = 0 then k
    else Nat.find (show ∃ x, A398589.legal k t x
      (fun s => if hs : s < t then rec s hs else 0) from by
        classical
        let candidates : Finset ℕ := (Finset.range (t + 1)).image (fun i => k + i)
        let h : ℕ → ℕ := fun s => if hs : s < t then rec s hs else 0
        let used : Finset ℕ := (Finset.range t).image h
        have hc : candidates.card = t + 1 := by
          dsimp [candidates]
          rw [Finset.card_image_iff.mpr]
          · simp
          · intro i hi j hj hij
            exact Nat.add_left_cancel hij
        have hu : used.card ≤ t := Finset.card_image_le.trans (by simp)
        obtain ⟨x, hx, hxu⟩ := Finset.exists_mem_notMem_of_card_lt_card
          (by omega : used.card < candidates.card)
        refine ⟨x, ?_, ?_⟩
        · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
          omega
        · intro s hs hsx
          exfalso
          apply hxu
          exact Finset.mem_image.mpr ⟨s, Finset.mem_range.mpr hs, hsx⟩)

noncomputable def A398589.row (k t : ℕ) : ℕ :=
  Nat.strongRec (motive := fun _ => ℕ) (rowStep k) t


theorem A398589.row_minimal (k t : ℕ) :
    legal k t (row k t) (row k) ∧ ∀ x, legal k t x (row k) → row k t ≤ x := by
  classical
  by_cases ht : t = 0
  · subst t
    have hz : row k 0 = k := by
      unfold row
      rw [Nat.strongRec_eq]
      simp [rowStep]
    simp [hz, legal]
  · have hstep : row k t = rowStep k t (fun m _ => row k m) := by
      unfold row
      rw [Nat.strongRec_eq]
    rw [hstep]
    unfold rowStep
    rw [dite_eq_right ht]
    generalize_proofs h
    have heq (x : ℕ) :
        legal k t x (fun s => if hs : s < t then row k s else 0) ↔ legal k t x (row k) := by
      unfold legal
      constructor
      · intro hx
        exact ⟨hx.1, fun s hs he => hx.2 s hs (by simpa [hs] using he)⟩
      · intro hx
        exact ⟨hx.1, fun s hs he => hx.2 s hs (by simpa [hs] using he)⟩
    let decidableLegal : DecidablePred (fun x => legal k t x
        (fun s => if _hs : s < t then row k s else 0)) := fun _ => by
      unfold legal
      infer_instance
    exact ⟨(heq _).mp (@Nat.find_spec _ decidableLegal h),
      fun x hx => @Nat.find_min' _ decidableLegal h x ((heq x).mpr hx)⟩

theorem A398589.target_eq :
    wishpool_target_prop ↔
      ∀ k : ℕ, 2 < k → ∀ p : ℕ, 0 < p → ∃ t : ℕ, row k (t + p) ≠ row k t := by
  delta wishpool_target_prop row rowStep legal
  rfl

open A398589

theorem A398589.eq_minimum_iff_dvd (k t : ℕ) :
    row k t = k ↔ k + 1 ∣ t := by
  induction t using Nat.strong_induction_on with
  | h t ih =>
    obtain ⟨legalValue, minimal⟩ := row_minimal k t
    constructor
    · intro equal
      by_contra notDiv
      let s := (k + 1) * (t / (k + 1))
      have split : s + t % (k + 1) = t := Nat.div_add_mod t (k + 1)
      have pos : 0 < t % (k + 1) := by
        by_contra! h
        exact notDiv (Nat.dvd_of_mod_eq_zero (by omega))
      have rem : t % (k + 1) < k + 1 := Nat.mod_lt _ (by omega)
      have before : s < t := by omega
      have earlier := (ih s before).2 (dvd_mul_right _ _)
      have gap := legalValue.2 s before (earlier.trans equal.symm)
      omega
    · rintro ⟨q, eq⟩
      apply le_antisymm (minimal k ⟨le_rfl, ?_⟩) legalValue.1
      intro s hs equal
      obtain ⟨r, rfl⟩ := (ih s hs).1 equal
      have less : r < q := (Nat.mul_lt_mul_left (by omega)).1 (eq ▸ hs)
      have next := Nat.mul_le_mul_left (k + 1) (show r + 1 ≤ q by omega)
      rw [Nat.mul_add, Nat.mul_one, ← eq] at next
      omega

theorem A398589.initial_ascending (k i : ℕ) (hi : i ≤ k) : row k i = k + i := by
  induction i using Nat.strong_induction_on with
  | h i ih =>
    obtain ⟨legalValue, minimal⟩ := row_minimal k i
    have upper : row k i ≤ k + i := by
      apply minimal _ ⟨by omega, ?_⟩
      intro s hs equal
      rw [ih s hs (by omega)] at equal
      omega
    apply le_antisymm upper
    by_contra! lt
    let s := row k i - k
    have slo : k ≤ row k i := legalValue.1
    have hs : s < i := by dsimp [s]; omega
    have earlier : row k s = row k i := (ih s hs (by omega)).trans (by dsimp [s]; omega)
    have gap := legalValue.2 s hs earlier
    omega

theorem A398589.banned_if_greedy_above {k t x : ℕ} (lower : k ≤ x)
    (above : x < row k t) : ∃ s, s < t ∧ row k s = x ∧ t ≤ s + x := by
  by_contra! no
  exact (not_le_of_gt above) ((row_minimal k t).2 x
    ⟨lower, fun s hs he => no s hs he⟩)

-- At the last large label, the nested ban windows force a descending block.
theorem A398589.descending_before_high_block {k b : ℕ} (hb : k ≤ b)
    (clock : row k b = k) (high : ∀ s, b < s → s ≤ b + k → 2*k < row k s)
    (i : ℕ) (hpos : 0 < i) (hi : i ≤ k) : row k (b-i) = k+i := by
  induction i using Nat.strong_induction_on with
  | h i ih =>
    have last := high (b+k) (by omega) (by omega)
    obtain ⟨s, hs, he, banned⟩ :=
      banned_if_greedy_above (k := k) (x := k+i) (by omega) (by omega : k+i < row k (b+k))
    have before : s < b := by
      by_contra! h
      rcases eq_or_lt_of_le h with h | h
      · rw [h, he] at clock
        omega
      · have bad := high s h (by omega)
        omega
    let j := b-s
    have hji : j ≤ i := by dsimp [j]; omega
    rcases eq_or_lt_of_le hji with h | h
    · have eq : b-i = s := by dsimp [j] at h; omega
      simpa only [eq] using he
    · have eq : b-j = s := by dsimp [j]; omega
      have low := ih j h (by dsimp [j]; omega) (by omega)
      rw [eq, he] at low
      omega

-- In the descending block, each next label is released exactly on its turn.
theorem A398589.prior_occurrence_for_descending_block {k b i : ℕ} (hb : k ≤ b)
    (hdiv : k + 1 ∣ b)
    (high : ∀ s, b < s → s ≤ b + k → 2*k < row k s)
    (hi : 0 < i) (hi' : i + 1 ≤ k) :
    ∃ s, s + (k + 1) + 2*i = b ∧ row k s = k+i := by
  have desc := descending_before_high_block hb ((eq_minimum_iff_dvd k b).2 hdiv) high
  have atI := desc i hi (by omega)
  have atNext := desc (i+1) (by omega) hi'
  obtain ⟨s, hs, he, banned⟩ := banned_if_greedy_above (k := k)
      (t := b-(i+1)) (x := k+i) (by omega) (by omega)
  have legalI := (row_minimal k (b-i)).1
  rw [atI] at legalI
  have legal := legalI.2 s (by omega) he
  exact ⟨s, by omega, he⟩

theorem A398589.no_high_block_odd {k b : ℕ} (hk : 2 < k) (odd : Odd k)
    (hb : k ≤ b) (hdiv : k + 1 ∣ b)
    (high : ∀ s, b < s → s ≤ b + k → 2*k < row k s) : False := by
  obtain ⟨j, hkj⟩ := odd
  let i := j + 1
  have hi : 0 < i := by dsimp [i]; omega
  have hi' : i + 1 ≤ k := by dsimp [i]; omega
  obtain ⟨s, time, he⟩ := prior_occurrence_for_descending_block hb hdiv high hi hi'
  have twice : 2*i = k+1 := by dsimp [i]; omega
  have divides : k+1 ∣ s := by
    have difference : b - (k+1)*2 = s := by omega
    rw [← difference]
    exact Nat.dvd_sub hdiv (dvd_mul_right _ _)
  have witness := (eq_minimum_iff_dvd k s).2 divides
  omega

-- Two forced earlier positions differ by one full cooldown for the second label.
theorem A398589.no_high_block_even {k b : ℕ} (hk : 6 ≤ k) (even : Even k)
    (hb : k ≤ b) (hdiv : k + 1 ∣ b)
    (high : ∀ s, b < s → s ≤ b + k → 2*k < row k s) : False := by
  obtain ⟨j, hkj⟩ := even
  let i := j + 2
  have hi : 0 < i := by dsimp [i]; omega
  have hi' : i + 1 ≤ k := by dsimp [i]; omega
  have twice : 2*i = k+4 := by dsimp [i]; omega
  obtain ⟨s, timeS, atS⟩ := prior_occurrence_for_descending_block hb hdiv high hi hi'
  obtain ⟨u, timeU, atU⟩ := prior_occurrence_for_descending_block
    (i := 1) hb hdiv high (by omega) (by omega)
  let v := u - 1
  have vBefore : v < u := by dsimp [v]; omega
  have vAboveMin : k < row k v := by
    have lower := (row_minimal k v).1.1
    by_contra! upper
    have divV := (eq_minimum_iff_dvd k v).1 (by omega)
    have diff : b - (v + (k+1)) = 3 := by dsimp [v]; omega
    have div3 : k+1 ∣ 3 :=
      diff ▸ Nat.dvd_sub hdiv (Nat.dvd_add divV (dvd_refl _))
    have bad := Nat.le_of_dvd (by omega : 0 < 3) div3
    omega
  have legalU := (row_minimal k u).1
  rw [atU] at legalU
  have vAbove : k+1 < row k v := by
    by_contra! upper
    have clash := legalU.2 v vBefore (by omega)
    dsimp [v] at clash
    omega
  obtain ⟨r, hr, atR, banned⟩ := banned_if_greedy_above (by omega) vAbove
  have distance := legalU.2 r (by omega) atR
  have eq : r = s := by dsimp [v] at banned; omega
  rw [eq, atS] at atR
  omega

theorem A398589.previous_occurrence_of_ban {k t x : ℕ}
    (ht : 0 < t) (hk : k ≤ x) (atT : row k t = x)
    (above : x < row k (t-1)) : ∃ s, s+x+1 = t ∧ row k s = x := by
  obtain ⟨s, hs, atS, banned⟩ := banned_if_greedy_above hk above
  have legal := (row_minimal k t).1
  rw [atT] at legal
  have gap := legal.2 s (by omega) atS
  exact ⟨s, by omega, atS⟩

-- In row four, the forced occurrences of five and seven lead to the same time.
theorem A398589.no_high_block_four {b : ℕ} (hb : 4 ≤ b) (hdiv : 5 ∣ b)
    (high : ∀ s, b < s → s ≤ b+4 → 8 < row 4 s) : False := by
  obtain ⟨s1, time1, atS1⟩ := prior_occurrence_for_descending_block (i := 1)
    hb hdiv high (by omega) (by omega)
  obtain ⟨s2, time2, atS2⟩ := prior_occurrence_for_descending_block (i := 2)
    hb hdiv high (by omega) (by omega)
  obtain ⟨s3, time3, atS3⟩ := prior_occurrence_for_descending_block (i := 3)
    hb hdiv high (by omega) (by omega)
  have aboveFive (t : ℕ) (ht : 0 < t) (atT : row 4 t = 5)
      (notDiv : ¬ 5 ∣ t-1) : 5 < row 4 (t-1) := by
    have lower := (row_minimal 4 (t-1)).1.1
    have notFour : row 4 (t-1) ≠ 4 :=
      fun he => notDiv ((eq_minimum_iff_dvd 4 (t-1)).1 he)
    have legal := (row_minimal 4 t).1
    rw [atT] at legal
    have notFive : row 4 (t-1) ≠ 5 := by
      intro he
      have gap := legal.2 (t-1) (by omega) he
      omega
    omega
  have pos1 : 0 < s1 := by omega
  have before1 := aboveFive s1 pos1 atS1 (by omega)
  obtain ⟨u, timeU, atU⟩ := previous_occurrence_of_ban pos1 (by omega) atS1 before1
  have posU : 0 < u := by
    by_contra! zero
    have minAtU := (eq_minimum_iff_dvd 4 u).2 (by omega)
    omega
  have beforeU := aboveFive u posU atU (by omega)
  obtain ⟨v, timeV, atV⟩ := previous_occurrence_of_ban posU (by omega) atU beforeU
  have sixBelow : 6 < row 4 s3 := by omega
  obtain ⟨w, hw, atW, hBanW⟩ := banned_if_greedy_above (by omega) sixBelow
  have legal2 := (row_minimal 4 s2).1
  rw [atS2] at legal2
  have gapW := legal2.2 w (by omega) atW
  let z := s3-1
  have pos3 : 0 < s3 := by omega
  have zLower := (row_minimal 4 z).1.1
  have notFour : row 4 z ≠ 4 := by
    intro he
    have divZ := (eq_minimum_iff_dvd 4 z).1 he
    dsimp [z] at divZ
    omega
  have notFive : row 4 z ≠ 5 := by
    intro he
    have legalZ := (row_minimal 4 z).1
    rw [he] at legalZ
    have gap := legalZ.2 u (by dsimp [z]; omega) atU
    dsimp [z] at gap
    omega
  have notSix : row 4 z ≠ 6 := by
    intro he
    have legalZ := (row_minimal 4 z).1
    rw [he] at legalZ
    have gap := legalZ.2 w (by dsimp [z]; omega) atW
    dsimp [z] at gap
    omega
  have notSeven : row 4 z ≠ 7 := by
    intro he
    have legal3 := (row_minimal 4 s3).1
    rw [atS3] at legal3
    have gap := legal3.2 z (by dsimp [z]; omega) he
    dsimp [z] at gap
    omega
  have aboveSeven : 7 < row 4 (s3-1) := by
    change 7 < row 4 z
    omega
  obtain ⟨y, timeY, atY⟩ := previous_occurrence_of_ban pos3 (by omega) atS3 aboveSeven
  have eq : y = v := by omega
  rw [eq, atV] at atY
  omega

-- A copy of the initial ascending block requires a preceding block of large labels.
theorem A398589.no_period_of_no_high_block (k : ℕ)
    (avoid : ∀ b, k ≤ b → k+1 ∣ b →
      (∀ s, b < s → s ≤ b + k → 2*k < row k s) → False)
    {p : ℕ} (hp : 0 < p) : ∃ t : ℕ, row k (t+p) ≠ row k t := by
  by_contra! pure
  have shift (t m : ℕ) : row k (t + m*p) = row k t := by
    induction m with
    | zero => simp
    | succ m ih => rw [Nat.succ_mul, ← Nat.add_assoc, pure, ih]
  let w := k+1
  let b := w * (2*p-1)
  have bsize : w ≤ b := by
    have mul := Nat.mul_le_mul_left w (show 1 ≤ 2*p-1 by omega)
    simpa only [Nat.mul_one] using mul
  have endBlock : b+w = (w*2)*p := by
    dsimp [b]
    rw [← Nat.mul_succ, show (2*p-1).succ = 2*p by omega, Nat.mul_assoc]
  have hdiv : k+1 ∣ b := dvd_mul_right _ _
  apply avoid b (by dsimp [w] at bsize; omega) hdiv
  intro s hs hlast
  by_contra! low
  have hmin : k ≤ row k s := (row_minimal k s).1.1
  let i := row k s - k
  have hi : i ≤ k := by dsimp [i]; omega
  have laterValue : row k (b+w+i) = k+i := by
    rw [endBlock, add_comm ((w*2)*p), shift, initial_ascending k i hi]
  have lateLegal := (row_minimal k (b+w+i)).1
  rw [laterValue] at lateLegal
  have gap := lateLegal.2 s (by dsimp [w]; omega) (by dsimp [i]; omega)
  dsimp [w] at gap
  omega


theorem wishpool_solution : wishpool_target_prop := by
  apply A398589.target_eq.mpr
  intro k hk p hp
  apply A398589.no_period_of_no_high_block k _ hp
  intro b hb hdiv high
  rcases Nat.even_or_odd k with even | odd
  · by_cases four : k = 4
    · subst k
      exact A398589.no_high_block_four hb hdiv high
    · obtain ⟨j, eq⟩ := even
      exact A398589.no_high_block_even (by omega) ⟨j, eq⟩ hb hdiv high
  · exact A398589.no_high_block_odd hk odd hb hdiv high
