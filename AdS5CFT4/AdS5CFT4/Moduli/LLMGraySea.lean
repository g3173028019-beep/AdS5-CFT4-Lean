import AdS5CFT4.Moduli.LLMBargmannSea
import AdS5CFT4.Moduli.LLMFermionDroplet
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series

/-! A genuinely different macroscopic half-BPS limit. Exact staircase
Young diagrams occupy only even oscillator levels, and their normalized
finite-rank projector gives a HALF-gray disk of twice the vacuum area,
not an ordinary black vacuum disk. -/
noncomputable section
namespace AdS5CFT4.Moduli.LLM
open Real Finset Filter AdS4CFT3.D4FluxHalfBPSFermiSea
open scoped Topology
def ladder(N:ℕ):GNO N:=⟨fun i↦i.val,fun _ _ h↦h⟩
theorem even_levels(N:ℕ)(i:Fin N):(fill (ladder N)).1 i=2*i.val:=by unfold fill ladder;dsimp;omega
theorem staircase_charge (N:ℕ):boxes (ladder N)=N*(N-1)/2:=triangular N
def evenSet(N:ℕ):Finset ℕ:=(range N).image (fun i↦2*i)
def evenSea(N:ℕ)(x:ℝ):ℝ:=∑i∈range N,weight x (2*i)
def oddSea(N:ℕ)(x:ℝ):ℝ:=∑i∈range N,weight x (2*i+1)
theorem even_symbol(N:ℕ)(z:ℂ):coherentFill (evenSet N) z=evenSea N (‖z‖^2):=by
  rw [coherent_trace,evenSet,evenSea,sum_image];intro i hi j hj eq;change 2*i=2*j at eq;omega
theorem parities(N:ℕ)(x:ℝ):evenSea N x+oddSea N x=seaProfile (2*N) x:=by
  induction N with
  | zero=>simp [evenSea,oddSea,seaProfile]
  | succ N ih=>
    unfold evenSea oddSea seaProfile at *
    rw [show 2*(N+1)=2*N+1+1 by omega];simp only [sum_range_succ]
    linarith only [ih]
theorem even_and_odd_total(x:ℝ):
    HasSum (fun i↦weight x (2*i)) ((1+exp (-2*x))/2) ∧
    HasSum (fun i↦weight x (2*i+1)) ((1-exp (-2*x))/2):=by
  have p:= (Real.hasSum_cosh x).mul_left (exp (-x))
  have m:= (Real.hasSum_sinh x).mul_left (exp (-x))
  simp only [weight,mul_div_assoc]
  have one:exp (-x)*exp x=1:=by rw [←Real.exp_add];simp
  have two:exp (-x)*exp (-x)=exp (-2*x):=by rw [←Real.exp_add];congr 1;ring
  constructor
  · convert p using 1;rw [Real.cosh_eq,mul_div_assoc',mul_add,one,two]
  · convert m using 1;rw [Real.sinh_eq,mul_div_assoc',mul_sub,one,two]
theorem gray_error (N:ℕ){x:ℝ}(hx:0≤x):
    0≤(1+exp (-2*x))/2-evenSea N x ∧ (1+exp (-2*x))/2-evenSea N x≤1-seaProfile (2*N) x ∧
    0≤evenSea N x ∧ evenSea N x≤seaProfile (2*N) x:=by
  obtain ⟨e,o⟩:=even_and_odd_total x
  have el:evenSea N x≤(1+exp (-2*x))/2:=by
    rw [←e.tsum_eq];exact e.summable.sum_le_tsum _ (fun i _↦weights_nonneg hx _)
  have ol:oddSea N x≤(1-exp (-2*x))/2:=by
    rw [←o.tsum_eq];exact o.summable.sum_le_tsum _ (fun i _↦weights_nonneg hx _)
  have en:0≤evenSea N x:=sum_nonneg (fun _ _↦weights_nonneg hx _)
  have on:0≤oddSea N x:=sum_nonneg (fun _ _↦weights_nonneg hx _)
  have pp:=parities N x
  exact ⟨sub_nonneg.mpr el,by linarith, en,by linarith⟩
theorem gray_limit{a:ℝ}(ha:0<a)(off:a≠2):
    Tendsto (fun N:ℕ↦evenSea N (a*N)) atTop (𝓝 (if a<2 then 1/2 else 0)):=by
  have ao: a/2≠1:=by intro h;apply off;linarith
  have b:= (sharp_disk_limit (a:=a/2) (by positivity) ao).comp
    (tendsto_atTop_atTop_of_monotone (fun i j h↦Nat.mul_le_mul_left 2 h) (fun i↦⟨i,by omega⟩))
  have adjust(N:ℕ):(a/2)*((2*N:ℕ):ℝ)=a*N:=by push_cast;ring
  change Tendsto (fun N:ℕ↦seaProfile (2*N) ((a/2)*((2*N:ℕ):ℝ))) atTop _ at b
  simp only [adjust] at b
  split_ifs with h
  · rw [if_pos (show a/2<1 by linarith)] at b
    have deficit:Tendsto (fun N:ℕ↦1-seaProfile (2*N) (a*N)) atTop (𝓝 0):=by simpa using b.const_sub 1
    have ge(N:ℕ):=gray_error N (x:=a*N) (by positivity)
    have small:=squeeze_zero (fun N↦(ge N).1) (fun N↦(ge N).2.1) deficit
    have et:Tendsto (fun N:ℕ↦exp (-2*(a*N))) atTop (𝓝 0):=by
      have e:0<exp (-2*a):=exp_pos _
      have l:exp (-2*a)<1:=Real.exp_lt_one_iff.mpr (by nlinarith)
      apply (tendsto_pow_atTop_nhds_zero_of_lt_one e.le l).congr
      intro N;rw [←Real.exp_natCast_mul];congr 1;ring
    have whole:=((et.const_add 1).div_const 2).sub small
    convert whole using 1 <;>simp <;>ring
  · rw [if_neg (show ¬a/2<1 by intro q;apply h;linarith)] at b
    exact squeeze_zero (fun N↦(gray_error N (x:=a*N) (by positivity)).2.2.1)
      (fun N↦(gray_error N (x:=a*N) (by positivity)).2.2.2) b
#print axioms staircase_charge
#print axioms even_symbol
#print axioms gray_limit
end AdS5CFT4.Moduli.LLM
