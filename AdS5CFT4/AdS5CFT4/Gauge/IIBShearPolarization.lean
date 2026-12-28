import AdS5CFT4.Gauge.IIBShearContraction
/-! # Polarization of the off-shell quartic functional
A concrete four-linear form for arbitrary sectional weights. Its first
and second polarizations will be evaluated on separately varied metric
jets, not obtained by varying a background scale. -/
noncomputable section
namespace AdS5CFT4.Gauge.IIBShear
open Finset
open scoped BigOperators
abbrev Weight (ι R:Type*):=ι→ι→R
variable {ι R:Type*} [Fintype ι] [CommRing R]
def Q4 (a b c d:Weight ι R):R:=
    (∑i,∑j,∑k,(a i j*b i j*(c i k*d i k)+2*(a i j*b i j)*(c i k*d j k)))-(∑i,∑j,a i j*b i j*c i j*d i j)
theorem diagonal4 (a:Weight ι R):Q4 a a a a=diagInvariant a:=by
  unfold Q4 diagInvariant gram
  simp only [sum_add_distrib,sum_sub_distrib,←mul_sum,pow_two]
  have E (i:ι):(∑j,a i j*a i j*(∑k,a i k*a i k))=(∑j,a i j*a i j)*(∑k,a i k*a i k):=by rw [Finset.sum_mul]
  simp_rw [E];simp only [←mul_assoc];ring
theorem Qadd0 (a b c d z:Weight ι R):Q4 (a+z) b c d=Q4 a b c d+Q4 z b c d:=by
  unfold Q4; simp only [Pi.add_apply,add_mul,mul_add,sum_add_distrib];ring
theorem Qscale0 (a b c d:Weight ι R) (k:R):Q4 (k • a) b c d=k*Q4 a b c d:=by
  unfold Q4;simp only [Pi.smul_apply,smul_eq_mul,mul_sub,Finset.mul_sum]
  congr 1 <;>apply sum_congr rfl <;>intro i _ <;>apply sum_congr rfl <;>intro j _
  · apply sum_congr rfl;intro l _;ring
  · ring
theorem Qadd1 (a b c d z:Weight ι R):Q4 a (b+z) c d=Q4 a b c d+Q4 a z c d:=by
  unfold Q4; simp only [Pi.add_apply,add_mul,mul_add,sum_add_distrib];ring
theorem Qscale1 (a b c d:Weight ι R) (k:R):Q4 a (k • b) c d=k*Q4 a b c d:=by
  unfold Q4;simp only [Pi.smul_apply,smul_eq_mul,mul_sub,Finset.mul_sum]
  congr 1 <;>apply sum_congr rfl <;>intro i _ <;>apply sum_congr rfl <;>intro j _
  · apply sum_congr rfl;intro l _;ring
  · ring
theorem Qadd2 (a b c d z:Weight ι R):Q4 a b (c+z) d=Q4 a b c d+Q4 a b z d:=by
  unfold Q4; simp only [Pi.add_apply,add_mul,mul_add,sum_add_distrib];ring
theorem Qscale2 (a b c d:Weight ι R) (k:R):Q4 a b (k • c) d=k*Q4 a b c d:=by
  unfold Q4;simp only [Pi.smul_apply,smul_eq_mul,mul_sub,Finset.mul_sum]
  congr 1 <;>apply sum_congr rfl <;>intro i _ <;>apply sum_congr rfl <;>intro j _
  · apply sum_congr rfl;intro l _;ring
  · ring
theorem Qadd3 (a b c d z:Weight ι R):Q4 a b c (d+z)=Q4 a b c d+Q4 a b c z:=by
  unfold Q4; simp only [Pi.add_apply,add_mul,mul_add,sum_add_distrib];ring
theorem Qscale3 (a b c d:Weight ι R) (k:R):Q4 a b c (k • d)=k*Q4 a b c d:=by
  unfold Q4;simp only [Pi.smul_apply,smul_eq_mul,mul_sub,Finset.mul_sum]
  congr 1 <;>apply sum_congr rfl <;>intro i _ <;>apply sum_congr rfl <;>intro j _
  · apply sum_congr rfl;intro l _;ring
  · ring

def L4 (w v:Weight ι R):=Q4 v w w w+Q4 w v w w+Q4 w w v w+Q4 w w w v
def B4 (w a b:Weight ι R):=Q4 a b w w+Q4 a w b w+Q4 a w w b+Q4 w a b w+Q4 w a w b+Q4 w w a b
theorem L_add (w a b:Weight ι R):L4 w (a+b)=L4 w a+L4 w b:=by unfold L4;rw [Qadd0,Qadd1,Qadd2,Qadd3];ring
theorem L_scale (w a:Weight ι R) (k:R):L4 w (k • a)=k*L4 w a:=by unfold L4;rw [Qscale0,Qscale1,Qscale2,Qscale3];ring
theorem B_left (w a b c:Weight ι R):B4 w (a+b) c=B4 w a c+B4 w b c:=by
  unfold B4;simp only [Qadd0,Qadd1,Qadd2];ring
theorem B_right (w a b c:Weight ι R):B4 w a (b+c)=B4 w a b+B4 w a c:=by
  unfold B4;simp only [Qadd1,Qadd2,Qadd3];ring
theorem B_scalel (w a b:Weight ι R) (k:R):B4 w (k • a) b=k*B4 w a b:=by
  unfold B4;simp only [Qscale0,Qscale1,Qscale2];ring
theorem B_scaler (w a b:Weight ι R) (k:R):B4 w a (k • b)=k*B4 w a b:=by
  unfold B4;simp only [Qscale1,Qscale2,Qscale3];ring
theorem L_base (w a:Weight ι R) (k:R):L4 (k • w) a=k^3*L4 w a:=by
  unfold L4;simp only [Qscale0,Qscale1,Qscale2,Qscale3];ring
theorem B_base (w a b:Weight ι R) (k:R):B4 (k • w) a b=k^2*B4 w a b:=by
  unfold B4;simp only [Qscale0,Qscale1,Qscale2,Qscale3];ring
#print axioms diagonal4
end AdS5CFT4.Gauge.IIBShear
