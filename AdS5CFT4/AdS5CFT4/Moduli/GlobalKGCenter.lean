import AdS5CFT4.Moduli.GlobalKGNorm
import AdS5CFT4.Moduli.D3GlobalProfile
import Mathlib.Analysis.SpecificLimits.Normed
/-! Selected free linear scalar globally regular modes at the AdS
center. Only l=0 has nonzero center value. P_n(0)=1 and the actual
constant unit S3 harmonic have fixed normalization. Inverse KG norm
therefore gives the center spectral weights without assuming the
expected bulk Green singularity. Positive-energy mode sum at positive
Euclidean time is a genuine convergent infinite sum. -/
noncomputable section
namespace AdS5CFT4.Moduli.GlobalKG
open Real Set Filter
open scoped Topology BigOperators

theorem zeroAngular_norm {L Δ:ℝ}(lp:0<L)(hp:2≤Δ)(n:ℕ):
    measuredKGnorm L Δ 0 n=L^3/(((n:ℝ)+1)*(n+Δ-1)):=by
  rw [(positive_measured_KGnorm lp hp 0 n).1]
  unfold omega closedNorm genericNorm
  norm_num
  have b:0<(n:ℝ)+Δ-1:=by linarith [show 0≤(n:ℝ) by positivity]
  have w:0<Δ+2*(n:ℝ):=by linarith [show 0≤(n:ℝ) by positivity]
  have g:Gamma ((n:ℝ)+2)=((n:ℝ)+1)*(n.factorial:ℝ):=by
    rw [show (n:ℝ)+2=((n+1:ℕ):ℝ)+1 by push_cast;ring,Gamma_nat_eq_factorial]
    simp [Nat.factorial_succ]
  have b':Gamma ((n:ℝ)+2+(Δ-1)-1)=((n:ℝ)+Δ-1)*Gamma ((n:ℝ)+Δ-1):=by
    convert Gamma_add_one b.ne' using 1 <;>congr 1 <;>ring
  rw [g,b',show (n:ℝ)+(Δ-1)=n+Δ-1 by ring,
    show 2*(n:ℝ)+2+(Δ-1)-1=Δ+2*n by ring]
  field_simp [b.ne',w.ne',(Gamma_pos_of_pos b).ne',lp.ne']
  <;>ring

def centerCoeff(L Δ:ℝ)(n:ℕ):ℝ:=
  (AdS5CFT4.Moduli.Global.area3.real univ*measuredKGnorm L Δ 0 n)⁻¹
theorem true_centerCoeff {L Δ:ℝ}(lp:0<L)(hp:2≤Δ)(n:ℕ):
    centerCoeff L Δ n=(((n:ℝ)+1)*(n+Δ-1))/(2*π^2*L^3):=by
  unfold centerCoeff
  rw [AdS5CFT4.Moduli.Global.unit3_area,zeroAngular_norm lp hp]
  have b:0<(n:ℝ)+Δ-1:=by linarith [show 0≤(n:ℝ) by positivity]
  field_simp [lp.ne',b.ne',pi_ne_zero]
  <;>ring
lemma choose2_formula (n:ℕ):((n+2).choose 2:ℝ)=((n:ℝ)+1)*(n+2)/2:=by
  have h:=congrArg (fun j:ℕ=>(j:ℝ)) (Nat.ascFactorial_eq_factorial_mul_choose n 2)
  norm_num [Nat.ascFactorial_succ,Nat.factorial] at h
  linarith
theorem center_geometric (Δ:ℝ){z:ℝ}(zp:0≤z)(zh:z<1):
    HasSum (fun n:ℕ=>((n:ℝ)+1)*(n+Δ-1)*z^n) ((Δ-1+(3-Δ)*z)/(1-z)^3):=by
  have hz:‖z‖<1:=by rwa [Real.norm_of_nonneg zp]
  have a:HasSum (fun n:ℕ=>(2:ℝ)*((n+2).choose 2:ℝ)*z^n) (2/(1-z)^3):=by
    convert (hasSum_choose_mul_geometric_of_norm_lt_one 2 hz).mul_left (2:ℝ) using 1
    · funext n;ring
    · ring
  have b:HasSum (fun n:ℕ=>(Δ-3)*((n+1).choose 1:ℝ)*z^n) ((Δ-3)/(1-z)^2):=by
    convert (hasSum_choose_mul_geometric_of_norm_lt_one 1 hz).mul_left (Δ-3) using 1
    · funext n;ring
    · ring
  convert a.add b using 1
  · funext n
    simp only [Pi.add_apply,choose2_formula,Nat.choose_one_right,Nat.cast_add,Nat.cast_one]
    ring
  · field_simp [(sub_pos.mpr zh).ne']
    ring

/-- The selected l=0 canonically normalized linear mode sum, not a
postulated complete nonperturbative Hilbert space. Euclidean time s
is dimensionless, and proper center separation is L*s. -/
def centerModeSum(L Δ s:ℝ):ℝ:=∑'n:ℕ,centerCoeff L Δ n*exp (-omega Δ 0 n*s)
theorem actual_center_sum {L Δ s:ℝ}(lp:0<L)(hp:2≤Δ)(sp:0<s):
    centerModeSum L Δ s=exp (-Δ*s)*(Δ-1+(3-Δ)*exp (-2*s))/
      (2*π^2*L^3*(1-exp (-2*s))^3):=by
  have zlt:exp (-2*s)<1:=exp_lt_one_iff.mpr (by linarith)
  have h:=center_geometric Δ (exp_pos (-2*s)).le zlt
  have e(n:ℕ):centerCoeff L Δ n*exp (-omega Δ 0 n*s)=
      (exp (-Δ*s)/(2*π^2*L^3))*(((n:ℝ)+1)*(n+Δ-1)*exp (-2*s)^n):=by
    rw [true_centerCoeff lp hp]
    have v:-omega Δ 0 n*s=-Δ*s+(n:ℝ)*(-2*s):=by unfold omega;simp;ring
    rw [v,exp_add,exp_nat_mul]
    ring
  unfold centerModeSum
  simp only [e,tsum_mul_left,h.tsum_eq]
  field_simp [pi_ne_zero,lp.ne',(sub_pos.mpr zlt).ne']
  <;>ring

#print axioms zeroAngular_norm
#print axioms true_centerCoeff
#print axioms actual_center_sum
end AdS5CFT4.Moduli.GlobalKG
