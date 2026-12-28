import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.PSeries
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic
/-! Independently integrated physical massless Bose/Fermi energy
distribution in arbitrary positive integral spatial dimension.
Actual exponential modes are absolutely integrable. For d=4
and d=9 this supplies the finite-truncation and full IIB local
optical WKB atmosphere coefficients. -/
noncomputable section
namespace AdS5CFT4.Gauge.BrickWall
open Real MeasureTheory Set Filter
def zetaMoment(d:ℕ):ℝ:=∑'n:ℕ,1/((n:ℝ)+1)^(d+1)
def bose(d:ℕ)(β p:ℝ):ℝ:=p^d/(exp (β*p)-1)
def fermi(d:ℕ)(β p:ℝ):ℝ:=p^d/(exp (β*p)+1)
def mode(d:ℕ)(β:ℝ)(n:ℕ)(p:ℝ):ℝ:=p^d*exp (-(((n:ℝ)+1)*β*p))
theorem mode_integral(d:ℕ){β:ℝ}(hβ:0<β)(n:ℕ):
    (∫p in Ioi (0:ℝ),mode d β n p)= (d.factorial:ℝ)/β^(d+1)*(1/((n:ℝ)+1)^(d+1)):=by
  have A:=Real.integral_rpow_mul_exp_neg_mul_Ioi (a:=(d:ℝ)+1) (r:=((n:ℝ)+1)*β)
    (by positivity) (by positivity)
  simp only [show (d:ℝ)+1-1=(d:ℝ) by ring,Real.rpow_natCast,Gamma_nat_eq_factorial] at A
  rw [show (d:ℝ)+1=((d+1:ℕ):ℝ) by push_cast;ring,Real.rpow_natCast] at A
  unfold mode
  rw [A,div_pow,mul_pow,one_pow]
  field_simp [hβ.ne',show (n:ℝ)+1≠0 by positivity]
theorem mode_hasSum(d:ℕ){β p:ℝ}(hβ:0<β)(hp:0<p):
    HasSum (fun n:ℕ=>mode d β n p) (bose d β p):=by
  let q:=exp (-(β*p))
  have hq:0<q:=exp_pos _
  have hlt:q<1:=exp_lt_one_iff.mpr (neg_neg_of_pos (mul_pos hβ hp))
  have H:∀n:ℕ,p^d*q*q^n=mode d β n p:=by
    intro n
    unfold q mode
    rw [←exp_natCast_mul,mul_assoc,←exp_add]
    congr 2
    ring
  have E:=(hasSum_geometric_of_lt_one hq.le hlt).mul_left (p^d*q)
  simp_rw [H] at E
  convert E using 1
  unfold bose q
  rw [exp_neg]
  have X:1<exp (β*p):=one_lt_exp_iff.mpr (mul_pos hβ hp)
  field_simp
  <;>ring
theorem moment_hasSum {d:ℕ}(hd:0<d):
    HasSum (fun n:ℕ=>1/((n:ℝ)+1)^(d+1)) (zetaMoment d):=by
  have S:=Real.summable_one_div_nat_pow.mpr (show 1<d+1 by omega)
  have P:Summable (fun n:ℕ=>1/((n:ℝ)+1)^(d+1)):=by
    simpa [Function.comp_def] using S.comp_injective Nat.succ_injective
  exact P.hasSum
theorem bose_integral(d:ℕ)(hd:0<d){β:ℝ}(hβ:0<β):
    (∫p in Ioi (0:ℝ),bose d β p)= (d.factorial:ℝ)*zetaMoment d/β^(d+1):=by
  have J:∀n:ℕ,Integrable (mode d β n) (volume.restrict (Ioi 0)):=by
    intro n;apply Integrable.of_integral_ne_zero
    rw [mode_integral d hβ]
    positivity
  have N(n:ℕ):(∫p in Ioi (0:ℝ),‖mode d β n p‖)=
      (d.factorial:ℝ)/β^(d+1)*(1/((n:ℝ)+1)^(d+1)):=by
    rw [←mode_integral d hβ]
    apply setIntegral_congr_fun measurableSet_Ioi
    intro p hp
    change |mode d β n p|=mode d β n p
    rw [abs_of_nonneg]
    unfold mode
    exact mul_nonneg (pow_nonneg hp.le _) (exp_pos _).le
  have S:=(moment_hasSum hd).mul_left ((d.factorial:ℝ)/β^(d+1))
  have A:=hasSum_integral_of_summable_integral_norm J (by simpa only [N] using S.summable)
  have E:(∫p in Ioi (0:ℝ),∑'n:ℕ,mode d β n p)=∫p in Ioi (0:ℝ),bose d β p:=
    setIntegral_congr_fun measurableSet_Ioi (fun p hp=>(mode_hasSum d hβ hp).tsum_eq)
  rw [E] at A
  simp only [mode_integral d hβ] at A
  rw [A.unique S]
  ring
theorem zetaMoment_pos {d:ℕ}(hd:0<d):0<zetaMoment d:=by
  have A: (1:ℝ)≤zetaMoment d:=by
    have H:∀n:ℕ,0≤1/((n:ℝ)+1)^(d+1):=by intro n;positivity
    have R:1/(((0:ℕ):ℝ)+1)^(d+1)≤zetaMoment d:=(moment_hasSum hd).summable.le_tsum 0 (fun n _=>H n)
    simpa using R
  linarith
theorem fermi_decompose(d:ℕ){β p:ℝ}(hβ:0<β)(hp:0<p):
    fermi d β p=bose d β p-2*bose d (2*β) p:=by
  have X:=one_lt_exp_iff.mpr (mul_pos hβ hp)
  have E:exp ((2*β)*p)=exp (β*p)^2:=by rw [sq,←exp_add];congr 1;ring
  unfold fermi bose
  rw [E]
  generalize exp (β*p)=x at X ⊢
  rw [show x^2-1=(x-1)*(x+1) by ring]
  field_simp [show x-1≠0 by linarith,show x+1≠0 by linarith]
  ring
theorem fermi_integral(d:ℕ)(hd:0<d){β:ℝ}(hβ:0<β):
    (∫p in Ioi (0:ℝ),fermi d β p)=(1-1/(2:ℝ)^d)*(d.factorial:ℝ)*zetaMoment d/β^(d+1):=by
  have J:∀b:ℝ,0<b→Integrable (bose d b) (volume.restrict (Ioi 0)):=by
    intro b hb;apply Integrable.of_integral_ne_zero
    rw [bose_integral d hd hb];have P:=zetaMoment_pos hd;positivity
  rw [setIntegral_congr_fun measurableSet_Ioi (fun p hp=>fermi_decompose d hβ hp),
    integral_sub (J β hβ) ((J (2*β) (by positivity)).const_mul 2),
    integral_const_mul,bose_integral d hd hβ,bose_integral d hd (by positivity:0<2*β),mul_pow,pow_succ (2:ℝ)]
  ring
#print axioms mode_integral
#print axioms bose_integral
#print axioms fermi_integral
end AdS5CFT4.Gauge.BrickWall
