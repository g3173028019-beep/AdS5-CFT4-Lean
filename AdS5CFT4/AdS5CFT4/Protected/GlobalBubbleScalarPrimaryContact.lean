import AdS5CFT4.Protected.BulkBubbleWeightUniqueness
import AdS5CFT4.Protected.GlobalQuarticEnergy
import AdS5CFT4.Protected.GlobalContactMeasuredEnergy
import AdS5CFT4.Protected.NormalLinearIsometry

noncomputable section
namespace AdS5CFT4.Protected.GlobalBubbleContact
open Real MeasureTheory Filter AdS5CFT4.Moduli.GlobalKG
open AdS5CFT4.Protected.BulkBubbleAdS5 AdS5CFT4.Protected.GlobalQuartic
open AdS5CFT4.Moduli.Global (area3 unit3_area)
open scoped Interval Topology

lemma dim_pos {d:ℝ}(D:2≤d)(n:ℕ):4≤energyDim (d+d) n:=dim_bound (by linarith) n

theorem actual_center_green {L d r:ℝ}(H:0<L)(D:2≤d)(R:0<r)(R1:r<1):
 centerModeSum L d (-Real.log r)=green d r/L^3:=by
 rw [actual_center_sum H D (by have T:=Real.log_neg R R1;linarith)]
 have A:Real.exp (-d*(-Real.log r))=r^d:=by rw [Real.rpow_def_of_pos R];congr 1;ring
 have B:Real.exp (-2*(-Real.log r))=r^2:=by rw [←Real.rpow_natCast r 2,Real.rpow_def_of_pos R];congr 1;push_cast;ring
 rw [A,B]
 unfold green numer
 have J:1-r^2≠0:=by nlinarith [mul_pos R (sub_pos.mpr R1)]
 field_simp [H.ne',Real.pi_ne_zero,J] <;> ring

/-- The physical scalar-representation decomposition is explicitly input:
B is the squared coefficient of the canonically normalized selected
primary's local scalar overlap. Wick gives the 2 on the RHS for φ². -/
theorem actual_primary_weight {L d:ℝ}(H:0<L)(D:2≤d)(B:ℕ→ℝ)
 (S:∀s:ℝ,0<s→HasSum (fun n=>B n*centerModeSum L (energyDim (d+d) n) s) (2*centerModeSum L d s^2)):
 ∀n,B n=2*weight d d n/L^3:=by
 let W:ℕ→ℝ:=fun n=>B n*L^3/2
 have A:∀r:ℝ,0 < r → r < 1 → HasSum (fun n=>W n*green (energyDim (d+d) n) r) (green d r*green d r):=by
  intro r R R1
  have T:0< -Real.log r:=by have J:=Real.log_neg R R1;linarith
  have E:= (S (-Real.log r) T).mul_left (L^6/2)
  have K (n:ℕ):centerModeSum L (energyDim (d+d) n) (-Real.log r)=green (energyDim (d+d) n) r/L^3:=actual_center_green H (le_trans (by norm_num) (dim_pos D n)) R R1
  simp_rw [K,actual_center_green H D R R1] at E
  convert E using 1
  · funext n;unfold W;field_simp [H.ne'] <;>ring
  · field_simp [H.ne'] <;>ring
 intro n
 have T:=actual_weight_unique d d D D W A n
 change B n*L^3/2=weight d d n at T
 apply (eq_div_iff (pow_pos H 3).ne').2
 linear_combination 2*T

def singleMeasure (L d:ℝ):ℝ:=area3.real Set.univ*(∫x in (0:ℝ)..1,volume L x*normalizedMode L d x^2)
lemma square_density {L d x:ℝ}(H:0<L)(D:4≤d)(X:0<x)(Y:x<1):
 volume L x*normalizedMode L d x^2=(L^5/2)*normFactor L d*x*(1-x)^(d-3):=by
 have E:0<normFactor L d:=by
  rw [actual_norm_factor H (by linarith)]
  exact div_pos (by linarith) (by positivity)
 have Q:0<1-x:=sub_pos.mpr Y
 unfold AdS5CFT4.Moduli.GlobalKG.volume normalizedMode
 rw [literal_ground_power (by linarith:2≤d),mul_pow,sq_sqrt E.le,
  ←Real.rpow_natCast ((1-x)^(d/2)) 2,←Real.rpow_mul Q.le,
  show (d/2)*((2:ℕ):ℝ)=d by push_cast;ring,
  show (1-x)^(d-3)=(1-x)^d/(1-x)^3 by rw [Real.rpow_sub Q];congr 1;exact Real.rpow_natCast (1-x) 3]
 field_simp [Q.ne'] <;>ring
lemma square_beta {d:ℝ}(D:4≤d):
 (∫x in (0:ℝ)..1,x*(1-x)^(d-3))=1/((d-2)*(d-1)):=by
 have P:0<d-2:=by linarith
 have Q:0<d-1:=by linarith
 have H:=AdS5CFT4.Protected.Witten.Contact.beta_integral (u:=2) (v:=d-2) (by norm_num) P
 simp only [show (2:ℝ)-1=1 by norm_num,Real.rpow_one,show d-2-1=d-3 by ring] at H
 rw [show (2:ℝ)+(d-2)=d by ring,show Real.Gamma 2=1 by simpa using (Real.Gamma_nat_eq_factorial 1),
  show Real.Gamma d=(d-1)*Real.Gamma (d-1) by convert Real.Gamma_add_one Q.ne' using 1 <;>congr 1<;>ring,
  show Real.Gamma (d-1)=(d-2)*Real.Gamma (d-2) by convert Real.Gamma_add_one P.ne' using 1 <;>congr 1<;>ring] at H
 rw [H]
 field_simp [P.ne',Q.ne',(Real.Gamma_pos_of_pos P).ne'] <;>ring

theorem actual_single_measure {L d:ℝ}(H:0<L)(D:4≤d):singleMeasure L d=L^2/(2*(d-2)):=by
 have A:(∫x in (0:ℝ)..1,volume L x*normalizedMode L d x^2)=((L^5/2)*normFactor L d)*(∫x in (0:ℝ)..1,x*(1-x)^(d-3)):=by
  rw [←intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr_Ioo_of_le zero_le_one
  intro x hx
  exact (square_density H D hx.1 hx.2).trans (by ring)
 unfold singleMeasure
 rw [A,square_beta D,actual_norm_factor H (by linarith),unit3_area]
 field_simp [H.ne',Real.pi_ne_zero,show d-2≠0 by linarith,show d-1≠0 by linarith] <;>ring

/-- Isometry covariance of the physical scalar overlap fixes its
shape to the same unit-KG lowest mode. B from vacuum spectral norm. -/
def diagRead (L d g:ℝ)(B:ℕ→ℝ)(n:ℕ):ℝ:=g/4*B n*singleMeasure L (energyDim (d+d) n)
def value (L d g:ℝ)(n:ℕ):ℝ:=g*weight d d n/(4*L*(energyDim (d+d) n-2))
theorem actual_diag {L d:ℝ}(H:0<L)(D:2≤d)(g:ℝ)(B:ℕ→ℝ)
 (S:∀s:ℝ,0<s→HasSum (fun n=>B n*centerModeSum L (energyDim (d+d) n) s) (2*centerModeSum L d s^2))(n:ℕ):diagRead L d g B n=value L d g n:=by
 unfold diagRead value
 rw [actual_primary_weight H D B S,actual_single_measure H (dim_pos D n)]
 field_simp [H.ne',show energyDim (d+d) n-2≠0 by have J:=dim_pos D n;linarith] <;>ring

theorem old_ground {L d:ℝ}(H:0<L)(D:2≤d)(g:ℝ):value L d g 0=g*(d-1)/(16*Real.pi^2*L*(2*d-1)):=by
 unfold value weight packet energyDim
 norm_num
 field_simp [H.ne',Real.pi_ne_zero,show 2*d-1≠0 by linarith,show 2*d-3≠0 by linarith,show d-1≠0 by linarith] <;>ring_nf
 rw [show (-6+d*22-d^2*24+d^3*8)=2*(d-1)*(2*d-1)*(2*d-3) by ring]
 field_simp [show d-1≠0 by linarith,show 2*d-1≠0 by linarith,show 2*d-3≠0 by linarith] <;>ring_nf
 have P:3-d*8+d^2*4≠0:=by rw [show 3-d*8+d^2*4=(2*d-1)*(2*d-3) by ring];exact mul_ne_zero (by linarith) (by linarith)
 have Q:-1+d*2≠0:=by linarith
 field_simp [P,Q] <;>ring

theorem old_first {L d:ℝ}(H:0<L)(D:2≤d)(g:ℝ):value L d g 1=4*d/(2*d+1)*value L d g 0:=by
 rw [old_ground H D]
 unfold value weight packet energyDim
 norm_num
 field_simp [H.ne',Real.pi_ne_zero,show 2*d+1≠0 by linarith,show 2*d-1≠0 by linarith,show d≠0 by linarith] <;>ring_nf
 rw [show -1+d^2*4=(2*d-1)*(2*d+1) by ring]
 field_simp [show 2*d-1≠0 by linarith,show 2*d+1≠0 by linarith] <;>ring_nf
 field_simp [show -1+d*2≠0 by linarith] <;>ring

theorem BF_all {L:ℝ}(H:0<L)(g:ℝ)(n:ℕ):
 value L 2 g n=g*((n:ℝ)+1)^3/(16*Real.pi^2*L*(4*((n:ℝ)+1)^2-1)):=by
 have N:0≤(n:ℝ):=Nat.cast_nonneg n
 unfold value weight packet energyDim
 norm_num
 field_simp [H.ne',Real.pi_ne_zero,show (n:ℝ)+1≠0 by linarith,show 3+2*(n:ℝ)≠0 by linarith,show 1+2*(n:ℝ)≠0 by linarith,show 4*((n:ℝ)+1)^2-1≠0 by nlinarith] <;>ring_nf
 rw [show (6+(n:ℝ)*22+(n:ℝ)^2*24+(n:ℝ)^3*8)=2*((n:ℝ)+1)*(2*(n:ℝ)+1)*(2*(n:ℝ)+3) by ring,show (3+(n:ℝ)*8+(n:ℝ)^2*4)=(2*(n:ℝ)+1)*(2*(n:ℝ)+3) by ring]
 field_simp [show (n:ℝ)+1≠0 by linarith,show 2*(n:ℝ)+1≠0 by linarith,show 2*(n:ℝ)+3≠0 by linarith] <;>ring

section LocalFock
open MvPolynomial Finset Complex AdS5CFT4.Perturbative.BargmannTransport
open AdS5CFT4.Protected.GlobalContactSpin AdS5CFT4.Protected.WickReal.Frame
open scoped ComplexConjugate Classical
variable {ι:Type*}[Fintype ι][DecidableEq ι]

lemma packetAdj (f:ι→ℂ)(p q:MvPolynomial ι ℂ):
 Gaussian.inner p (create f*q)=Gaussian.inner (annih f p) q:=by
 have H:Gaussian.inner (create f*q) p=Gaussian.inner q (annih f p):=by
  simpa [create,annih,creation,annihilation] using measured_ca (fun i=>conj (f i)) q p
 simpa only [inner_conj] using congrArg conj H
lemma hom_orth (Q F:MvPolynomial ι ℂ)(m:ℕ)(hQ:Q.IsHomogeneous 2)(hF:F.IsHomogeneous m)(D:m≠2):Gaussian.inner Q F=0:=by
 rw [Gaussian.inner_coeff]
 apply sum_eq_zero;intro n hn
 have J:n.degree=2:=by by_contra! E;exact (mem_support_iff.mp hn) (hQ.coeff_eq_zero E)
 rw [hF.coeff_eq_zero (by rw [J];exact Ne.symm D)]
 simp

/-- Exact true normal-ordered measured local diagonal for *any* finite
quadratic Fock packet with its measured double-annihilation read c.
No other particle sector is silently dropped from the original polynomial. -/
theorem actual_full_contact (f:ι→ℂ)(Q:MvPolynomial ι ℂ)(hQ:Q.IsHomogeneous 2)(c:ℂ)
 (A:annih f (annih f Q)=C c):Gaussian.inner Q (fullNormal f Q)=6*conj c*c:=by
 have H6:((create f)^4*Q).IsHomogeneous 6:=by simpa using ((create_degree f).pow 4).mul hQ
 have H4:(C 4*(create f)^3*annih f Q:MvPolynomial ι ℂ).IsHomogeneous 4:=by simpa using (((create_degree f).pow 3).C_mul (4:ℂ)).mul (annih_degree f Q hQ)
 have E:fullNormal f Q=(create f)^4*Q+C 4*(create f)^3*annih f Q+C 6*((create f)^2*C c):=by
  unfold fullNormal;rw [A,annih_C,annih_zero];simp;ring
 rw [E,AdS5CFT4.Perturbative.BargmannTransport.inner_add_right,AdS5CFT4.Perturbative.BargmannTransport.inner_add_right,hom_orth Q _ 6 hQ H6 (by decide),hom_orth Q _ 4 hQ H4 (by decide),zero_add,zero_add,inner_scalarR,pow_two,mul_assoc,packetAdj,packetAdj,A,constant_vac]
 simp;ring
end LocalFock

#print axioms actual_primary_weight
#print axioms actual_single_measure
#print axioms actual_diag
#print axioms old_first
#print axioms BF_all
#print axioms actual_full_contact
end AdS5CFT4.Protected.GlobalBubbleContact
