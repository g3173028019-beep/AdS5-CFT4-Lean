import AdS5CFT4.SUSY.HarmonicPairBosRotation
/-! Algebraic contraction of the actual two-site rotation. These
lemmas use both orthonormality of the site matrix and associative
operator multiplication; signs of odd generators are unchanged
because the site rotation itself is even. -/
noncomputable section
namespace AdS5CFT4.SUSY.HarmonicPair
open scoped Classical
variable {A : Type*} [Ring A] [Algebra ℂ A]

def forward (θ : ℝ) (T : A) (X : Bool→A) : Prop :=
  ∀ s, T*X s=w θ s false • (X false*T)+w θ s true • (X true*T)
def backward (θ : ℝ) (T : A) (X : Bool→A) : Prop :=
  ∀ t, X t*T=w θ false t • (T*X false)+w θ true t • (T*X true)

theorem forward_to_backward (θ : ℝ) (T : A) (X : Bool→A) (h : forward θ T X) :
  backward θ T X := by
  intro t
  rw [h false,h true,smul_add,smul_add,smul_smul,smul_smul,smul_smul,smul_smul,
      add_add_add_comm,←add_smul,←add_smul,col_orth,col_orth]
  cases t <;> simp

theorem backward_to_forward (θ : ℝ) (T : A) (X : Bool→A) (h : backward θ T X) :
  forward θ T X := by
  intro s
  rw [h false,h true,smul_add,smul_add,smul_smul,smul_smul,smul_smul,smul_smul,
      add_add_add_comm,←add_smul,←add_smul,row_orth,row_orth]
  cases s <;> simp

lemma forward_neg (θ : ℝ) (T : A) (X : Bool→A) (h : forward θ T X) :
  forward θ T (fun s => -X s) := by
  intro s
  simp only [mul_neg,neg_mul,smul_neg]
  rw [h,neg_add]

theorem total_bilinear (θ : ℝ) (T : A) (U V : Bool→A)
    (hu : forward θ T U) (hv : backward θ T V) :
  T*(U false*V false+U true*V true)=(U false*V false+U true*V true)*T := by
  calc
    _ = (T*U false)*V false+(T*U true)*V true := by rw [mul_add,mul_assoc,mul_assoc]
    _ = U false*(w θ false false • (T*V false)+w θ true false • (T*V true))+
      U true*(w θ false true • (T*V false)+w θ true true • (T*V true)) := by
      rw [hu false,hu true]
      simp only [add_mul,smul_mul_assoc,mul_add,mul_smul_comm,mul_assoc]
      rw [add_add_add_comm]
    _ = _ := by rw [←hv false,←hv true,add_mul,mul_assoc,mul_assoc]

#print axioms forward_to_backward
#print axioms backward_to_forward
#print axioms total_bilinear
end AdS5CFT4.SUSY.HarmonicPair
