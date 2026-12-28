import AdS5CFT4.Perturbative.GiantMagnonGeometry
import AdS5CFT4.Perturbative.FourCuspTdualFlux

/-! # Finite physical momentum and finite E−J of the infinite string

The two endpoints on the equator differ in angle by p, not by the continuous
worldsheet wave number. Subtract the physical time and rotation Noether
integrals on the SAME finite cutoff interval before its ends are removed.
This avoids an undefined subtraction of two individually infinite charges. -/
noncomputable section
namespace AdS5CFT4.Perturbative.GiantMagnon
open Real Filter CircularString
open scoped Topology Interval
set_option linter.unusedSimpArgs false

def energy (T t L R : ℝ) :=T*(∫_ : ℝ in L..R,timeDensity 1 t)
def spin (T c s t L R : ℝ) :=T*(∫x in L..R,angular (n c s t x) (nt c s t x))

theorem sech_cont : Continuous h:=continuous_const.div continuous_cosh (fun u=>(cosh_pos u).ne')
theorem excess {s c : ℝ} (S : 0<s) (C : c^2+s^2=1) (T t L R : ℝ) :
    energy T t L R-spin T c s t L R=T*s*(w (rapid c s t R)-w (rapid c s t L)):=by
  have hc : Continuous (fun x=>h (rapid c s t x)^2):=(sech_cont.comp (show Continuous (rapid c s t) by unfold rapid;fun_prop)).pow 2
  have I (x : ℝ) : HasDerivAt (fun z=>s*w (rapid c s t z)) (h (rapid c s t x)^2) x:=by
    apply (((w_jet _).comp x (sigma_rapid c s t x)).const_mul s).congr_deriv;field_simp [S.ne']
  have F:=intervalIntegral.integral_eq_sub_of_hasDerivAt (a:=L) (b:=R) (fun x _=>I x) (hc.intervalIntegrable _ _)
  simp only [energy,spin,(densities 1 0 0 t 0).1,(fun x=>(metric_charge S C t x).2.2.2.2)]
  rw [intervalIntegral.integral_sub intervalIntegrable_const (hc.intervalIntegrable _ _),F];ring

theorem rapid_ends {s : ℝ} (S : 0<s) (c t : ℝ) :
    Tendsto (rapid c s t) atTop atTop ∧ Tendsto (rapid c s t) atBot atBot:=by
  have U : Tendsto (fun x : ℝ=>x-c*t) atTop atTop:=by simpa [sub_eq_add_neg] using tendsto_atTop_add_const_right atTop (-(c*t)) tendsto_id
  have V : Tendsto (fun x : ℝ=>x-c*t) atBot atBot:=by simpa [sub_eq_add_neg] using tendsto_atBot_add_const_right atBot (-(c*t)) tendsto_id
  exact ⟨U.atTop_div_const S,V.atBot_div_const S⟩

theorem far : Tendsto w atTop (𝓝 1) ∧ Tendsto w atBot (𝓝 (-1)) ∧
    Tendsto h atTop (𝓝 0) ∧ Tendsto h atBot (𝓝 0):=by
  have T : Tendsto w atTop (𝓝 1):=FourCusp.Tdual.tanh_lim
  have b:=T.comp (tendsto_neg_atBot_atTop (G:=ℝ))
  have B : Tendsto w atBot (𝓝 (-1)):=by
    change Tendsto (fun t=>tanh t) atBot (𝓝 (-1))
    simpa only [Function.comp_def,w,tanh_neg,Pi.neg_apply,neg_neg] using b.neg
  have H : Tendsto h atTop (𝓝 0):=by
    have V : Tendsto (fun t : ℝ=>2*exp (-t)) atTop (𝓝 0):=by simpa using tendsto_exp_neg_atTop_nhds_zero.const_mul 2
    apply squeeze_zero (fun (_ : ℝ)=>by unfold h;positivity) _ V
    intro x;unfold h;rw [div_le_iff₀ (cosh_pos _),cosh_eq,exp_neg];field_simp; nlinarith [exp_pos x]
  refine ⟨T,B,H,?_⟩
  change Tendsto (fun x : ℝ=>1/cosh x) atBot (𝓝 0)
  simpa only [Function.comp_def,h,cosh_neg] using H.comp (tendsto_neg_atBot_atTop (G:=ℝ))

theorem endpoint {c s : ℝ} (S : 0<s) (t a b d : ℝ) :
    Tendsto (fun σ=>mode a b d c s t σ) atTop (𝓝 (c*A a b t+s*B a b t)) ∧
    Tendsto (fun σ=>mode a b d c s t σ) atBot (𝓝 (c*A a b t-s*B a b t)):=by
  obtain ⟨T,L⟩:=rapid_ends S c t
  obtain ⟨F,G,I,K⟩:=far
  constructor
  · simpa [mode,x,Function.comp_def] using ((((F.comp T).const_mul (B a b t)).add ((I.comp T).const_mul d)).const_mul s).const_add (c*A a b t)
  · simpa [mode,x,Function.comp_def,sub_eq_add_neg] using ((((G.comp L).const_mul (B a b t)).add ((K.comp L).const_mul d)).const_mul s).const_add (c*A a b t)

theorem equatorial_winding {p : ℝ} (P : 0<p) (Q : p<2*π) (t : ℝ) :
    Tendsto (fun σ=>n (cos (p/2)) (sin (p/2)) t σ 0) atTop (𝓝 (cos (t+p/2))) ∧
    Tendsto (fun σ=>n (cos (p/2)) (sin (p/2)) t σ 1) atTop (𝓝 (sin (t+p/2))) ∧
    Tendsto (fun σ=>n (cos (p/2)) (sin (p/2)) t σ 0) atBot (𝓝 (cos (t-p/2))) ∧
    Tendsto (fun σ=>n (cos (p/2)) (sin (p/2)) t σ 1) atBot (𝓝 (sin (t-p/2))) :=by
  have S:=sin_pos_of_pos_of_lt_pi (show 0<p/2 by linarith) (by linarith)
  obtain ⟨U,V⟩:=endpoint (c:=cos (p/2)) S t 1 0 0
  obtain ⟨W,Y⟩:=endpoint (c:=cos (p/2)) S t 0 1 0
  simpa [n,aaxis,baxis,daxis,A,B,cos_add,cos_sub,sin_add,sin_sub,sub_eq_add_neg,mul_comm,add_comm] using And.intro U (And.intro W (And.intro V Y))

theorem classical_charge {p : ℝ} (P : 0<p) (Q : p<2*π) (tau t : ℝ) :
    let s:=sin (p/2);let c:=cos (p/2);let T:=tau/(2*π);
    Tendsto (fun R=>energy T t (-R) R-spin T c s t (-R) R) atTop (𝓝 (tau/π*s)):=by
  have S:=sin_pos_of_pos_of_lt_pi (show 0<p/2 by linarith) (by linarith)
  have C : cos (p/2)^2+sin (p/2)^2=1:=by linarith [sin_sq_add_cos_sq (p/2)]
  obtain ⟨U,V⟩:=rapid_ends S (cos (p/2)) t
  have L:=((far.1.comp U).sub ((far.2.1.comp V).comp (tendsto_neg_atTop_atBot (G:=ℝ)))).const_mul (tau/(2*π)*sin (p/2))
  dsimp only;simp_rw [excess S C]
  rw [show tau/(2*π)*sin (p/2)*(1- -1)=tau/π*sin (p/2) by ring] at L
  simpa only [Function.comp_apply] using L
end AdS5CFT4.Perturbative.GiantMagnon
#print axioms AdS5CFT4.Perturbative.GiantMagnon.classical_charge
