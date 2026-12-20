import Mathlib

def A398589.Certificate.value (data : ℕ → ℕ) (cut period time : ℕ) : ℕ :=
  data (if time < cut then time else cut + (time - cut) % period)

def A398589.LocalGreedy (row : ℕ → ℕ) (k time : ℕ) : Prop :=
  k ≤ row time ∧
  (∀ lag : Fin (row time), lag.val < time →
    row (time - (lag.val + 1)) ≠ row time) ∧
  ∀ x : Fin (row time), k ≤ x.val →
    ∃ lag : Fin x.val, lag.val < time ∧ row (time - (lag.val + 1)) = x.val

instance (row : ℕ → ℕ) (k time : ℕ) : Decidable (A398589.LocalGreedy row k time) := by
  unfold A398589.LocalGreedy
  infer_instance

theorem A398589.Certificate.value_add_period (data : ℕ → ℕ) (cut period time : ℕ)
    (ht : cut ≤ time) : value data cut period (time + period) = value data cut period time := by
  unfold value
  rw [ite_eq_right (by omega), ite_eq_right (by omega : ¬ time < cut),
    show time + period - cut = (time - cut) + period by omega, Nat.add_mod_right]

theorem A398589.Certificate.localGreedy_of_finite (data : ℕ → ℕ) (k cut period bound : ℕ)
    (hperiod : 0 < period)
    (hfinite : ∀ t : Fin (cut + bound + period),
      value data cut period t.val ≤ bound ∧ LocalGreedy (value data cut period) k t.val) :
    ∀ t, value data cut period t ≤ bound ∧ LocalGreedy (value data cut period) k t := by
  let row := value data cut period
  intro t
  induction t using Nat.strong_induction_on with
  | h t ih =>
    by_cases ht : t < cut + bound + period
    · exact hfinite ⟨t, ht⟩
    let u := t - period
    have hu : cut + bound ≤ u := by dsimp [u]; omega
    have hut : u < t := by dsimp [u]; omega
    have htu : t = u + period := by dsimp [u]; omega
    obtain ⟨hub, huk, huLegal, huMin⟩ := ih u hut
    have huv : row t = row u := by
      rw [htu]
      exact value_add_period data cut period u (by omega)
    have hlag (j : ℕ) (hj : j < bound) : row (t - (j + 1)) = row (u - (j + 1)) := by
      rw [show t - (j + 1) = u - (j + 1) + period by omega]
      exact value_add_period data cut period _ (by omega)
    change row u ≤ bound at hub
    change row t ≤ bound ∧ LocalGreedy row k t
    refine ⟨huv ▸ hub, ?_⟩
    unfold LocalGreedy
    rw [huv]
    refine ⟨huk, ?_, ?_⟩
    · intro lag _
      rw [hlag lag.val (lag.isLt.trans_le hub)]
      exact huLegal lag (lag.isLt.trans_le (hub.trans (by omega)))
    · intro x hx
      obtain ⟨lag, hlagu, heq⟩ := huMin x hx
      exact ⟨lag, hlagu.trans hut, (hlag lag.val (lag.isLt.trans (x.isLt.trans_le hub))).trans heq⟩
