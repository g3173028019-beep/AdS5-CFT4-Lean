import AdS5CFT4.SUSY.SupercurrentImproveClifford
/-! Actual SO(6) infinitesimal R-rotation for any distinct
pair of the six scalar labels. The same real Clifford
generator acts on the gaugino. The spin and scalar actions
are not separately fitted: their exact opposite Yukawa
rotation follows from these commutators in the real
ten-dimensional matrices. -/
noncomputable section
open Matrix BigOperators
namespace AdS5CFT4.SUSY.ClassicalSYM.RNoether
open IIBSpin AdS5CFT4.Gauge Supercurrent

def spinRotation(a b:ScalarLabel):M32:=(1/2:ℂ) • (g10 (intIndex a)*g10 (intIndex b))
def rGamma(a b:ScalarLabel)(i:I10):M32:=
 if i=intIndex a then -g10 (intIndex b) else if i=intIndex b then g10 (intIndex a) else 0

lemma idx_distinct{a b:ScalarLabel}(h:a≠b):intIndex a≠intIndex b:=by simpa [intIndex] using h
lemma actual_anti(i j:I10)(h:i≠j):g10 i*g10 j= -(g10 j*g10 i):=by
 exact eq_neg_of_add_eq_zero_left (by rw [metric_cliff];simp [metric,h])
lemma scalar_gamma_square(a:ScalarLabel):g10 (intIndex a)*g10 (intIndex a)=1:=by
 rw [g10_sq,internal_sig,one_smul]
lemma KGamma_a(a b:ScalarLabel)(h:a≠b):
 spinRotation a b*g10 (intIndex a)-g10 (intIndex a)*spinRotation a b= -g10 (intIndex b):=by
 have E:=actual_anti (intIndex b) (intIndex a) (Ne.symm (idx_distinct h))
 unfold spinRotation
 rw [smul_mul_assoc,mul_smul_comm,←smul_sub,mul_assoc (g10 (intIndex a)),E,mul_neg,←mul_assoc,
   scalar_gamma_square,one_mul]
 module
lemma KGamma_b(a b:ScalarLabel)(h:a≠b):
 spinRotation a b*g10 (intIndex b)-g10 (intIndex b)*spinRotation a b=g10 (intIndex a):=by
 have E:=actual_anti (intIndex b) (intIndex a) (Ne.symm (idx_distinct h))
 unfold spinRotation
 rw [smul_mul_assoc,mul_smul_comm,←smul_sub,mul_assoc (g10 (intIndex a)),scalar_gamma_square,mul_one,
    ←mul_assoc,E,neg_mul,mul_assoc,scalar_gamma_square,mul_one]
 module
lemma KGamma_other(a b:ScalarLabel)(i:I10)(ha:i≠intIndex a)(hb:i≠intIndex b):
 spinRotation a b*g10 i=g10 i*spinRotation a b:=by
 unfold spinRotation
 rw [smul_mul_assoc,mul_smul_comm,mul_assoc,
   actual_anti (intIndex b) i (Ne.symm hb),mul_neg,←mul_assoc,
   actual_anti (intIndex a) i (Ne.symm ha),neg_mul,neg_neg,mul_assoc]

theorem actual_spin_scalar_rotation(a b:ScalarLabel)(h:a≠b)(i:I10):
 spinRotation a b*g10 i-g10 i*spinRotation a b=rGamma a b i:=by
 by_cases ha:i=intIndex a
 · rw [ha,rGamma,if_pos rfl,KGamma_a a b h]
 · by_cases hb:i=intIndex b
   · have E:intIndex b≠intIndex a:=Ne.symm (idx_distinct h)
     rw [hb,rGamma,if_neg E,if_pos rfl,KGamma_b a b h]
   · rw [rGamma,if_neg ha,if_neg hb,KGamma_other _ _ i ha hb,sub_self]
lemma KGamma_ext(a b:ScalarLabel)(μ:Space):
 spinRotation a b*g10 (extIndex μ)=g10 (extIndex μ)*spinRotation a b:=
 KGamma_other a b _ (ext_ne_int μ a) (ext_ne_int μ b)

theorem rotation_charge(a b:ScalarLabel)(h:a≠b):
 (spinRotation a b)ᵀ*chargeC= -(chargeC*spinRotation a b):=by
 unfold spinRotation
 simp only [Matrix.transpose_smul,Matrix.transpose_mul,smul_mul_assoc,mul_smul_comm]
 rw [mul_assoc,charge_intertwine,mul_neg,←mul_assoc,charge_intertwine,neg_mul,neg_neg,
    mul_assoc,actual_anti (intIndex b) (intIndex a) (Ne.symm (idx_distinct h)),mul_neg,smul_neg]
lemma spin_charge_gamma_transpose(a b:ScalarLabel)(h:a≠b)(i:I10):
 (chargeC*spinRotation a b*g10 i)ᵀ= -(chargeC*g10 i*spinRotation a b):=by
 rw [Matrix.transpose_mul,Matrix.transpose_mul,charge_skew,mul_neg,rotation_charge a b h,neg_neg,
   ←mul_assoc,charge_intertwine,neg_mul]
lemma rotation_current_skew(a b:ScalarLabel)(h:a≠b)(μ:Space):
 (chargeC*g10 (extIndex μ)*spinRotation a b)ᵀ= -(chargeC*g10 (extIndex μ)*spinRotation a b):=by
 have E:chargeC*g10 (extIndex μ)*spinRotation a b=chargeC*spinRotation a b*g10 (extIndex μ):=by
  rw [mul_assoc,←KGamma_ext a b μ,←mul_assoc]
 calc
  _=(chargeC*spinRotation a b*g10 (extIndex μ))ᵀ:=congrArg Matrix.transpose E
  _=_:=spin_charge_gamma_transpose a b h _
#print axioms actual_spin_scalar_rotation
#print axioms rotation_charge
#print axioms spin_charge_gamma_transpose
#print axioms rotation_current_skew
end AdS5CFT4.SUSY.ClassicalSYM.RNoether
