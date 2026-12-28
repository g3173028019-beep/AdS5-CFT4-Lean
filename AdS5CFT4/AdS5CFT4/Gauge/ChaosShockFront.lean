import AdS5CFT4.Gauge.ChaosKruskal
import AdS5CFT4.Gauge.ChaosNullShell
import AdS5CFT4.Gauge.ChaosYukawa
/-! # D3 shock mass, boost, and speed from the actual shell junction
The physical planar Green function has a 1/R prefactor. A ballistic
ray has limiting log growth κ−mc, not literally constant amplitude
at c=v_B. A matter source/OTOC dictionary is a separate physical input. -/
noncomputable section
namespace AdS5CFT4.Gauge.Chaos
open Real Filter Set AdS5CFT4.Moduli.Black
open scoped Topology
def kap (L H:ℝ):=2*H/L^2
def screen (L H:ℝ):=sqrt 6*H/L^2
theorem original_jump (V h:ℝ) (g:Fin 3→ℝ) (D:Fin 3→Fin 3→ℝ):
    Shell.expansion (nullCoef 0) (warp 0) (deriv nullCoef 0) (deriv warp 0) (V+h) g D-
    Shell.expansion (nullCoef 0) (warp 0) (deriv nullCoef 0) (deriv warp 0) V 0 0=(∑i,D i i)-6*h:=by
  rw [Shell.jump,screening_from_chart,horizon_data.2.1,div_one]
def boost (κ t:ℝ) (p:ℝ×ℝ):ℝ×ℝ:=(exp (-κ*t)*p.1,exp (κ*t)*p.2)
def shift (s:ℝ) (p:ℝ×ℝ):ℝ×ℝ:=(p.1,p.2+s)
theorem amplified (κ t s:ℝ) (p:ℝ×ℝ):boost κ t (shift s (boost κ (-t) p))=shift (exp (κ*t)*s) p:=by
  ext <;>simp [boost,shift,mul_add,←mul_assoc,←exp_add] <;>ring_nf <;>simp
def shock (κ m t R:ℝ):=exp (κ*t)*yukawa m R
theorem ray_growth {c:ℝ} (hc:0<c) (κ m:ℝ):
    Tendsto (fun t:ℝ=>log (shock κ m t (c*t))/t) atTop (𝓝 (κ-m*c)):=by
  have a:4*π*c≠0:=by positivity
  have E (t:ℝ) (ht:0<t):log (shock κ m t (c*t))/t=(κ-m*c)-log (4*π*c)/t-log t/t:=by
    unfold shock yukawa;rw [log_mul (exp_pos _).ne' (by positivity),log_exp,log_div (exp_pos _).ne' (by positivity),log_exp,
      show 4*π*(c*t)=4*π*c*t by ring,log_mul a ht.ne']
    field_simp [ht.ne'] <;>ring
  have c0:Tendsto (fun t:ℝ=>log (4*π*c)/t) atTop (𝓝 0):=tendsto_const_nhds.div_atTop tendsto_id
  have L:Tendsto (fun t:ℝ=>log t/t) atTop (𝓝 0):=by simpa using Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero
  have R: Tendsto (fun t:ℝ=>(κ-m*c)-log (4*π*c)/t-log t/t) atTop (𝓝 (κ-m*c)):=by simpa using! ((tendsto_const_nhds (x:=κ-m*c)).sub c0).sub L
  exact R.congr' ((eventually_gt_atTop (0:ℝ)).mono fun t ht=>(E t ht).symm)
theorem butterfly {L H:ℝ} (hl:0<L) (hh:0<H):
    kap L H=2*π*hawkingT L H ∧ (kap L H/screen L H)^2=(2/3:ℝ) ∧
    (∀ c:ℝ, 0<c→(Tendsto (fun t:ℝ=>log (shock (kap L H) (screen L H) t (c*t))/t) atTop (𝓝 0) ↔ c=kap L H/screen L H)):=by
  have s:0<screen L H:=by unfold screen;positivity
  have S:sqrt (6:ℝ)^2=6:=sq_sqrt (by norm_num)
  refine ⟨?_,?_,?_⟩
  · unfold kap hawkingT;field_simp [hl.ne',pi_ne_zero] <;>ring
  · unfold kap screen;rw [div_pow];field_simp [hl.ne',hh.ne',show sqrt (6:ℝ)≠0 by positivity];nlinarith
  · intro c hc;constructor
    · intro h;have z:=tendsto_nhds_unique (ray_growth hc (kap L H) (screen L H)) h
      apply (eq_div_iff s.ne').2;linear_combination -z
    · rintro rfl;have z:kap L H-screen L H*(kap L H/screen L H)=0:=by field_simp [s.ne'];ring
      simpa [z] using ray_growth hc (kap L H) (screen L H)
#print axioms original_jump
#print axioms butterfly
end AdS5CFT4.Gauge.Chaos
