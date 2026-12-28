import AdS5CFT4.Protected.HiddenTenProjectiveKernel

/-! The actual 2222 hidden generating seed expressed as the original
positive projective AdS5 D_2422 integral. Standard Dbar external
distance normalization is the physical convention of 1809.09173
Eq.5.18; the integral itself and its absolute normalization are
taken from the independently verified unequal-weight D transform.
This fixes a genuine position-space seed for the charge lift. -/
noncomputable section
namespace AdS5CFT4.Protected.HiddenTen
open Real MeasureTheory Finset Set
open AdS5CFT4.Protected.Witten.Contact.Four.Unequal
open AdS5CFT4.Protected.Witten.Contact.Four.Mellin
open AdS5CFT4.Protected.Witten AdS5CFT4.Protected.Witten.Contact AdS5CFT4.Protected.Witten.Contact.Four
open scoped Classical

def seedWt:Wt:=![2,4,2,2]
def seedWeights:Weights:=⟨2,4,2,2,by norm_num,by norm_num,by norm_num,by norm_num,by norm_num⟩

def physicalQ(a b c e:Four.E4):Dist:=![dist a b^2,dist c e^2,dist b c^2,dist a e^2,dist a c^2,dist b e^2]
lemma physical_positive{a b c e:Four.E4}(H:separated a b c e):∀i,0<physicalQ a b c e i:=by
 intro i
 fin_cases i <;>simp [physicalQ,sq_pos_of_pos (dist_pos.mpr H.1),
   sq_pos_of_pos (dist_pos.mpr H.2.1),sq_pos_of_pos (dist_pos.mpr H.2.2.1),
   sq_pos_of_pos (dist_pos.mpr H.2.2.2.1),sq_pos_of_pos (dist_pos.mpr H.2.2.2.2.1),
   sq_pos_of_pos (dist_pos.mpr H.2.2.2.2.2)]

lemma actual_Q_read(a b c e:Four.E4)(t:Shape):Qpos (physicalQ a b c e) t=projectiveQ a b c e t:=by
 unfold Qpos pairParam param physicalQ ends projectiveQ pairsQ coords
 simp [Fin.sum_univ_succ];ring

lemma seed_projective_read(a b c e:Four.E4)(H:separated a b c e)(t:Shape)(ht:t∈cone):
 projectiveDensity seedWt 4 (physicalQ a b c e) t=projective seedWeights a b c e t:=by
 have P:=projectiveQ_pos H ht
 obtain ⟨A,B,C⟩:=ht
 simp only [Set.mem_Ioi] at A B C
 unfold projectiveDensity projective
 rw [actual_Q_read]
 have D:seedWeights.D=5:=by norm_num [seedWeights,Weights.D]
 rw [D]
 unfold weight seedWt param Unequal.lengths coords
 norm_num [seedWeights,Fin.prod_univ_succ,rpow_neg_eq_inv_rpow,Real.rpow_ofNat]
 <;>ring

/-- The actual selected (2,4,2,2) bulk kernel is absolutely
integrable: combine the two weight-two factors at the first and
third endpoints by the square inequality, obtaining two true
(4,4,2) three-point kernels satisfying strict triangle conditions. -/
theorem seed_L1{a b c e:Four.E4}(H:separated a b c e):Integrable (Unequal.density seedWeights a b c e) (halfSpace 4):=by
 let d:Data 4:=⟨3,1,1,by norm_num,by norm_num,by norm_num,by norm_num⟩
 have I:Integrable (fun X=>fullDensity d a b e X+fullDensity d c b e X) (halfSpace 4):=
  (full_integrable d H.1 H.2.2.2.2.1 H.2.2.1).add
  (full_integrable d H.2.2.2.1.symm H.2.2.2.2.1 H.2.2.2.2.2)
 apply I.mono' (by unfold Unequal.density Kraw;fun_prop)
 filter_upwards [Four.Derivative.positive_height] with X Z
 rw [Real.norm_of_nonneg (density_pos seedWeights a b c e Z).le]
 let A:=X.1/(dist X.2 a^2+X.1^2)
 let C:=X.1/(dist X.2 c^2+X.1^2)
 let W:=X.1^(-(5:ℝ))*Kraw 4 X.1 X.2 b*Kraw 2 X.1 X.2 e
 have Q:A^2*C^2≤A^4+C^4:=by nlinarith [sq_nonneg (A^2-C^2),sq_nonneg (A*C)]
 have WP:0≤W:=by unfold W Kraw;positivity
 have L:=mul_le_mul_of_nonneg_left Q WP
 unfold Unequal.density fullDensity d seedWeights Kraw Data.a Data.b Data.c
 norm_num [Real.rpow_ofNat]
 unfold A C W Kraw at L
 norm_num [Real.rpow_ofNat] at L
 nlinarith only [L]

lemma seed_scale:amplitudeScale seedWeights=4*π^2:=by
 unfold amplitudeScale seedWeights Weights.D Weights.gammaNorm
 norm_num [show Gamma (2:ℝ)=1 from by rw [show (2:ℝ)=(1:ℕ)+1 by norm_num,Gamma_nat_eq_factorial];norm_num,
  show Gamma (4:ℝ)=6 from by rw [show (4:ℝ)=(3:ℕ)+1 by norm_num,Gamma_nat_eq_factorial];norm_num,
  show Gamma (3:ℝ)=2 from by rw [show (3:ℝ)=(2:ℕ)+1 by norm_num,Gamma_nat_eq_factorial];norm_num,
  show Gamma (5:ℝ)=24 from by rw [show (5:ℝ)=(4:ℕ)+1 by norm_num,Gamma_nat_eq_factorial];norm_num]
 <;>ring

theorem actual_seed_integral{a b c e:Four.E4}(H:separated a b c e)(I:Integrable (Unequal.density seedWeights a b c e) (halfSpace 4)):
 J seedWt 4 (physicalQ a b c e)=(6/π^2)*Dfun seedWeights a b c e:=by
 unfold J
 rw [integral_congr_ae (cone_ae.mono (seed_projective_read a b c e H)),actual_unequal_projective seedWeights H I,seed_scale]
 norm_num
 field_simp [pi_ne_zero] <;>ring

theorem actual_seed_abs{a b c e:Four.E4}(H:separated a b c e):
 Integrable (projectiveDensity seedWt 4 (physicalQ a b c e)) triples:=by
 have T:=actual_seed_integral H (seed_L1 H)
 have P:0<J seedWt 4 (physicalQ a b c e):=by
  rw [T];exact mul_pos (by positivity) (Dfun_pos seedWeights a b c e (seed_L1 H))
 apply Integrable.of_integral_ne_zero
 intro Z
 unfold J at P
 rw [Z,mul_zero] at P
 exact (lt_irrefl 0) P

/-- Standard external factors of the Dbar convention, in the
physical ordered distances: q4=q13, q5=q24, q3=q14, q1=q34. -/
def DbarSeed(q:Dist):ℝ:= (q 4)^3*(q 5)^4/(q 3*q 1)*J seedWt 4 q
def hiddenU(q:Dist):ℝ:=q 0*q 1/(q 4*q 5)
def seedDen(q:Dist):ℝ:=q 4*q 3*q 1
def hiddenPositionSeed(q:Dist):ℝ:= -J seedWt 4 q/seedDen q

theorem actual_lift_seed(q:Dist)(P:∀i,0<q i):
 hiddenPositionSeed q= -(hiddenU q)^4*DbarSeed q/(q 0*q 1)^4:=by
 unfold hiddenPositionSeed hiddenU DbarSeed seedDen
 field_simp [(P 0).ne',(P 1).ne',(P 3).ne',(P 4).ne',(P 5).ne']
 <;>ring

#print axioms actual_seed_integral
#print axioms actual_lift_seed
end AdS5CFT4.Protected.HiddenTen
