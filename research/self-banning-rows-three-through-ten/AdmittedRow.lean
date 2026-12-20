import Certificate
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

theorem A398589.target_eq :
    wishpool_target_prop ↔
      ∀ k : ℕ, 2 < k → ∀ p : ℕ, 0 < p → ∃ t : ℕ, row k (t + p) ≠ row k t := by
  delta wishpool_target_prop row rowStep legal
  rfl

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

theorem A398589.legal_of_certificate_value {r : ℕ → ℕ} {k t : ℕ}
    (h : LocalGreedy r k t) : legal k t (r t) r := by
  refine ⟨h.1, ?_⟩
  intro s hs he
  by_contra! hts
  have hlag : t - s - 1 < r t := by omega
  exact h.2.1 ⟨t - s - 1, hlag⟩ (by dsimp; omega) (by
    change r (t - (t - s - 1 + 1)) = r t
    rwa [show t - (t - s - 1 + 1) = s by omega])

theorem A398589.certificate_agrees (r : ℕ → ℕ) (k : ℕ)
    (hg : ∀ t, LocalGreedy r k t) (t : ℕ) : r t = row k t := by
  induction t using Nat.strong_induction_on with
  | h t ih =>
    have transport (s : ℕ) (hs : s < t) : r s = row k s := ih s hs
    have hlaw := row_minimal k t
    have hr := legal_of_certificate_value (hg t)
    have hle : row k t ≤ r t := by
      apply hlaw.2 (r t)
      exact ⟨hr.1, fun s hs he => hr.2 s hs ((transport s hs).trans he)⟩
    apply Nat.le_antisymm _ hle
    by_contra! hlt
    obtain ⟨lag, hlag, he⟩ := (hg t).2.2 ⟨row k t, hlt⟩ hlaw.1.1
    change r (t - (lag.val + 1)) = row k t at he
    have ht : t - (lag.val + 1) < t := by omega
    have hin : t ≤ t - (lag.val + 1) + row k t := by
      have hlt' : lag.val < row k t := lag.isLt
      omega
    exact (not_lt_of_ge hin) (hlaw.1.2 _ ht ((transport _ ht).symm.trans he))

theorem A398589.Certificate.noPeriod (data : ℕ → ℕ) {k cut period bound t u : ℕ}
    (hperiod : 0 < period)
    (hfinite : ∀ j : Fin (cut + bound + period),
      value data cut period j.val ≤ bound ∧ LocalGreedy (value data cut period) k j.val)
    (hu : cut ≤ t + u * period)
    (hmismatch : value data cut period (t + u * period) ≠ value data cut period t) :
    ∀ p, 0 < p → ∃ j, row k (j + p) ≠ row k j := by
  let r := value data cut period
  have hrow (j : ℕ) : r j = row k j := certificate_agrees r k
    (fun i => (localGreedy_of_finite data k cut period bound hperiod hfinite i).2) j
  have tail_law (j : ℕ) : r ((t + u * period) + j * period) = r (t + u * period) := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [Nat.succ_mul, ← Nat.add_assoc]
      exact (value_add_period data cut period _ (by omega)).trans ih
  intro p hp
  by_contra! pure
  have pure_mul (j : ℕ) : row k (t + p * j) = row k t := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [Nat.mul_succ, ← Nat.add_assoc]
      exact (pure (t + p * j)).trans ih
  have index : t + u * period + (u * (p - 1)) * period = t + p * (u * period) := by
    calc
      _ = t + ((p - 1) + 1) * (u * period) := by ring
      _ = _ := by rw [show p - 1 + 1 = p by omega]
  have hz := tail_law (u * (p - 1))
  rw [index, hrow, hrow, pure_mul] at hz
  exact hmismatch ((hrow _).trans (hz.symm.trans (hrow _).symm))
