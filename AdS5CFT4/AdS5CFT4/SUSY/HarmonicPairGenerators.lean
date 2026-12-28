import AdS5CFT4.SUSY.HarmonicPairFock
import AdS5CFT4.SUSY.HarmonicPairIntertwiner
/-! Actual full bilinear particle-hole gl(4|4) singleton
generators summed over two sites commute with the literal angular
rotation, not only the number-conserving compact generators.
In particular Q,S and translations/special conformal generators
are included, since their orientations are precisely these U,V. -/
noncomputable section
namespace AdS5CFT4.SUSY.HarmonicPair

def U (s : Bool) : SI→PairOp
 | .inl (.inl i) => BC s (.inl i)
 | .inl (.inr i) => BA s (.inr i)
 | .inr i => FC s i

def V (s : Bool) : SI→PairOp
 | .inl (.inl i) => BA s (.inl i)
 | .inl (.inr i) => -BC s (.inr i)
 | .inr i => FA s i

def E (s : Bool) (i j : SI) : PairOp := U s i*V s j
def totalE (i j : SI) : PairOp := E false i j + E true i j

lemma actual_U (θ : ℝ) (i : SI) : forward θ (T θ) (fun s=>U s i) := by
  rcases i with (i|i)
  · rcases i with (i|i)
    · exact fun s => creator_bos_rotation θ s (.inl i)
    · exact backward_to_forward θ _ _ (fun s => annihilator_bos_rotation θ s (.inr i))
  · exact fun s => creator_ferm_rotation θ s i

lemma actual_V (θ : ℝ) (i : SI) : backward θ (T θ) (fun s=>V s i) := by
  rcases i with (i|i)
  · rcases i with (i|i)
    · exact fun s => annihilator_bos_rotation θ s (.inl i)
    · exact forward_to_backward θ _ _ (forward_neg θ _ _ (fun s => creator_bos_rotation θ s (.inr i)))
  · exact fun s => annihilator_ferm_rotation θ s i

theorem actual_global_bilinear (θ : ℝ) (i j : SI) :
    T θ * totalE i j = totalE i j * T θ :=
  total_bilinear θ _ _ _ (actual_U θ i) (actual_V θ j)

#print axioms actual_global_bilinear
end AdS5CFT4.SUSY.HarmonicPair
