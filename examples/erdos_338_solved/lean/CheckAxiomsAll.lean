import Erdos338.Main

-- Verify exact definitional type match against google-deepmind/formal-conjectures 338.lean
example :
    ∃ f : ℕ → ℕ, ∀ (A : Set ℕ) (h : ℕ), Erdos338.HasOrder A h →
      (∃ t, Erdos338.HasRestrictedOrder A t) → Erdos338.HasRestrictedOrder A (f h) :=
  Erdos338.erdos_338.variants.bounded_by_order

#print axioms Erdos338.erdos_338.variants.bounded_by_order
#print axioms Erdos338.hhp_2007_conjecture_1
#print axioms Erdos338.card_ordSumset_Icc_le
#print axioms Erdos338.uniform_finite_group_completeness
#print axioms Erdos338.kneser_infinite_ap
#print axioms Erdos338.record_f3_ge_7
#print axioms Erdos338.record_f4_ge_16
