import AdS5CFT4.Protected.JanusDilatonSolution
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-! Both ends of the actual proper chart reach the boundary of
the warp factor, with finite positive upper-half-plane sources.
The finite source difference is a dilaton geodesic on a vertical
constant-axion line; we assert neither the BPS interface entropy
nor quantum protection for this non-SUSY solution. -/
noncomputable section
namespace AdS5CFT4.Protected.DilatonJanus.Branch
open Filter Set Real
open scoped Topology
lemma y_at_plus(B:Branch):B.y B.radius=0:=by unfold y;rw [B.radius_sq];ring
lemma y_at_minus(B:Branch):B.y (-B.radius)=0:=by unfold y;rw [neg_sq,B.radius_sq];ring
theorem y_both_ends(B:Branch):
    Tendsto (fun u=>B.y (B.inv u)) atTop (𝓝[>] (0:ℝ))∧
    Tendsto (fun u=>B.y (B.inv u)) atBot (𝓝[>] (0:ℝ)):=by
  constructor
  · apply tendsto_nhdsWithin_iff.mpr
    refine ⟨?_,Filter.Eventually.of_forall (fun u=>(B.interior_y (B.inv_spec u).1).1)⟩
    rw [←B.y_at_plus]
    exact B.y_cont.continuousAt.tendsto.comp B.inverse_plus
  · apply tendsto_nhdsWithin_iff.mpr
    refine ⟨?_,Filter.Eventually.of_forall (fun u=>(B.interior_y (B.inv_spec u).1).1)⟩
    rw [←B.y_at_minus]
    exact B.y_cont.continuousAt.tendsto.comp B.inverse_minus
theorem warp_both_ends(B:Branch):Tendsto B.A atTop atTop∧Tendsto B.A atBot atTop:=by
  obtain ⟨H,J⟩:=B.y_both_ends
  unfold A warp
  have F:∀{l:Filter ℝ},Tendsto (fun u=>B.y (B.inv u)) l (𝓝[>] (0:ℝ))→
      Tendsto (fun u=> -log (B.y (B.inv u))/2) l atTop:=by
    intro l h
    have E:=tendsto_neg_atTop_iff.mpr (tendsto_log_nhdsGT_zero.comp h)
    change Tendsto (fun u=> -log (B.y (B.inv u))) l atTop at E
    convert E.const_mul_atTop (show (0:ℝ)<1/2 by norm_num) using 1
    funext u;ring
  exact ⟨F H,F J⟩
def tau(B:Branch)(a u:ℝ):ℂ:=(a:ℂ)+Complex.I*(exp (-B.phi u):ℂ)
def tauPlus(B:Branch)(a:ℝ):ℂ:=(a:ℂ)+Complex.I*(exp (-B.scalar B.radius):ℂ)
def tauMinus(B:Branch)(a:ℝ):ℂ:=(a:ℂ)+Complex.I*(exp (-B.scalar (-B.radius)):ℂ)
theorem physical_tau_ends(B:Branch)(a:ℝ):
    Tendsto (B.tau a) atTop (𝓝 (B.tauPlus a))∧
    Tendsto (B.tau a) atBot (𝓝 (B.tauMinus a)):=by
  obtain ⟨H,J⟩:=B.end_sources
  have C:Continuous (fun p:ℝ=>(a:ℂ)+Complex.I*(exp (-p):ℂ)):=by fun_prop
  exact ⟨C.continuousAt.tendsto.comp H,C.continuousAt.tendsto.comp J⟩
theorem actual_source_ratio(B:Branch)(a:ℝ):
    0<(B.tauPlus a).im∧0<(B.tauMinus a).im∧
      (B.tauMinus a).im/(B.tauPlus a).im=exp B.jump:=by
  unfold tauPlus tauMinus jump
  have H(p:ℝ):((a:ℂ)+Complex.I*(exp (-p):ℂ)).im=exp (-p):=by
    simp only [Complex.add_im,Complex.ofReal_im,Complex.mul_im,Complex.I_re,Complex.I_im,Complex.ofReal_re,zero_mul,one_mul,zero_add]
  rw [H,H]
  refine ⟨exp_pos _,exp_pos _,?_⟩
  rw [←exp_sub]
  congr 1;ring
#print axioms warp_both_ends
#print axioms physical_tau_ends
#print axioms actual_source_ratio
end AdS5CFT4.Protected.DilatonJanus.Branch
