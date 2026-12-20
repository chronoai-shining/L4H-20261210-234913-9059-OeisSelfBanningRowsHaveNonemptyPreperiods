import Solution

namespace A398589

private theorem second_at {k t : ℕ} (notClock : ¬ k+1 ∣ t)
    (available : legal k t (k+1) (row k)) : row k t = k+1 := by
  obtain ⟨used, choose⟩ := row_minimal k t
  have upper := choose _ available
  have notMin : row k t ≠ k := fun e => notClock ((eq_minimum_iff_dvd k t).1 e)
  have lower := used.1
  omega

private theorem nextSecond {k u : ℕ} (atU : row k u = k+1)
    (v : ℕ) (hu : u + (k+1) < v) (hv : v ≤ u + (k+1)+2)
    (notClock : ¬ k+1 ∣ v) (gapClock : v = u+(k+1)+2 → k+1 ∣ v-1) :
    row k v = k+1 := by
  apply second_at notClock
  refine ⟨by omega, ?_⟩
  intro s hs he
  by_cases leU : s ≤ u
  · omega
  by_cases h : s ≤ u+(k+1)
  · have legal := (row_minimal k s).1
    have same : row k u = row k s := atU.trans he.symm
    have impossible := legal.2 u (by omega) same
    omega
  · have delayed : v = u+(k+1)+2 := by omega
    have minAtS : row k (v-1) = k := (eq_minimum_iff_dvd k _).2 (gapClock delayed)
    have sLast : s = v-1 := by omega
    rw [sLast, minAtS] at he
    omega

private theorem second_at_cycle_start (k : ℕ) (hk : 0 < k) (m : ℕ) :
    row k (1+m*(k+1)^2) = k+1 := by
  let w := k+1
  induction m with
  | zero =>
    simpa using initial_ascending k 1 (by omega)
  | succ m ih =>
    let start := m*w^2
    have startClock : w ∣ start := by
      refine ⟨m*w, ?_⟩
      dsimp [start]
      ring
    have startValue : row k (start+1) = k+1 := by
      simpa [start, w, Nat.add_comm] using ih
    have within (j : ℕ) (hj : j < k) :
        row k (start+1+j*(w+1)) = k+1 := by
      induction j with
      | zero => simpa using startValue
      | succ j prev =>
        have before := prev (by omega)
        let u := start+1+j*(w+1)
        let v := start+1+(j+1)*(w+1)
        have diff : v = u+w+1 := by dsimp [u,v]; ring
        have repr : v = start+(j+1)*w+(j+2) := by dsimp [v]; ring
        have div : ¬ w ∣ v := by
          intro h
          have small : 0 < j+2 := by omega
          have mult : w ∣ start+(j+1)*w := Nat.dvd_add startClock (dvd_mul_left _ _)
          have diff' : v - (start+(j+1)*w) = j+2 := by omega
          have size := Nat.le_of_dvd small (diff' ▸ Nat.dvd_sub h mult)
          dsimp [w] at size
          omega
        exact nextSecond before v (by omega) (by omega) div (by omega)
    let u := start+1+(k-1)*(w+1)
    let v := 1+(m+1)*w^2
    have uval : row k u = k+1 := within (k-1) (by omega)
    have diff : v = u+w+2 := by
      have eq : (k-1)+1 = k := by omega
      dsimp [u,v,start,w]
      have he : ((k-1)+1)*(k+2) = k*(k+2) := congrArg (· * (k+2)) eq
      rw [Nat.add_mul, Nat.one_mul] at he
      nlinarith
    have lastClock : w ∣ v-1 := by
      have eq : v-1 = (m+1)*w*w := by simp [v, pow_two, mul_assoc]
      rw [eq]
      exact dvd_mul_left _ _
    have notClock : ¬ w ∣ v := by
      intro div
      have eq : v-(v-1) = 1 := by omega
      have oneDiv := eq ▸ Nat.dvd_sub div lastClock
      have size := Nat.le_of_dvd (by decide : 0 < 1) oneDiv
      omega
    exact nextSecond uval v (by omega) (by omega) notClock (fun _ => lastClock)

theorem at_least_three_before_periodic (k : ℕ) (hk : 2 < k) (p : ℕ) (hp : 0 < p) :
    ∃ t, 2 ≤ t ∧ row k (t+p) ≠ row k t := by
  by_contra! periodic
  let w := k+1
  have shift (t m : ℕ) (ht : 2 ≤ t) : row k (t+m*p) = row k t := by
    induction m with
    | zero => simp
    | succ m ih => rw [Nat.succ_mul, ← Nat.add_assoc, periodic _ (by omega), ih]
  let q := p*w^2
  have hq : 0 < q := by dsimp [q,w]; positivity
  have globalShift (t : ℕ) : row k (t+q) = row k t := by
    by_cases good : 2 ≤ t
    · simpa only [q, Nat.mul_comm p] using shift t (w^2) good
    have cases : t=0 ∨ t=1 := by omega
    rcases cases with rfl | rfl
    · have clock : k+1 ∣ q := by
        change w ∣ p*w^2
        rw [pow_two, ← Nat.mul_assoc]
        exact dvd_mul_left _ _
      have zero : row k 0 = k := (eq_minimum_iff_dvd k 0).2 (dvd_zero _)
      simpa [zero] using (eq_minimum_iff_dvd k q).2 clock
    · have one := initial_ascending k 1 (by omega)
      rw [one]
      exact second_at_cycle_start k (by omega) p
  obtain ⟨t, ht⟩ := (target_eq.mp wishpool_solution) k hk q hq
  exact ht (globalShift t)

#print axioms at_least_three_before_periodic

end A398589
