import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic
/-! The literal original D3BIonTransverseWave.worldResidual is
 g''+ω²(1+Q²/z⁴)g, from actual flat-spectator DBI and prior
 reciprocal string-length transform. Local optical coordinate x
 has derivative √(1+Q²/z⁴); no quantum scattering input. -/
noncomputable section
namespace AdS5CFT4.Moduli.BIonOpticalScattering
open Real Filter Set
open scoped Topology
def root(Q z:ℝ):ℝ:=sqrt (sqrt (z^4+Q^2))
def amp(Q z:ℝ):ℝ:=z/root Q z
def ampD(Q z:ℝ):ℝ:=Q^2/root Q z^5
def ampDD(Q z:ℝ):ℝ:= -5*Q^2*z^3/root Q z^9
def optic(Q z:ℝ):ℝ:=1/(amp Q z)^2
def opticD(Q z:ℝ):ℝ:= -2*ampD Q z/(amp Q z)^3
def potential(Q z:ℝ):ℝ:=5*Q^2*z^6/(z^4+Q^2)^3
lemma root_pos (Q:ℝ){z:ℝ}(zp:0<z):0<root Q z:=by unfold root;positivity
lemma root4(Q:ℝ){z:ℝ}(zp:0<z):root Q z^4=z^4+Q^2:=by
 unfold root
 rw [show (sqrt (sqrt (z^4+Q^2)))^4=((sqrt (sqrt (z^4+Q^2)))^2)^2 by ring,sq_sqrt (sqrt_nonneg _),sq_sqrt (by positivity)]
lemma rootJet(Q:ℝ){z:ℝ}(zp:0<z):HasDerivAt (root Q) (z^3/(root Q z)^3) z:=by
 have h:0<z^4+Q^2:=by positivity
 have j:=((hasDerivAt_pow 4 z).add_const (Q^2)).sqrt h.ne'
 apply (j.sqrt (sqrt_pos.mpr h).ne').congr_deriv
 have e:sqrt (z^4+Q^2)=root Q z^2:=by unfold root;rw [sq_sqrt (sqrt_nonneg _)]
 change (4:ℝ)*z^3/(2*sqrt (z^4+Q^2))/(2*root Q z)=z^3/root Q z^3
 rw [e];field_simp [(root_pos Q zp).ne'] <;>ring
lemma amp_pos(Q:ℝ){z:ℝ}(zp:0<z):0<amp Q z:=div_pos zp (root_pos Q zp)
lemma ampJet(Q:ℝ){z:ℝ}(zp:0<z):HasDerivAt (amp Q) (ampD Q z) z:=by
 have p:=root_pos Q zp
 apply ((hasDerivAt_id' z).div (rootJet Q zp) p.ne').congr_deriv
 change (1*root Q z-z*(z^3/root Q z^3))/(root Q z)^2=Q^2/root Q z^5
 calc _=(root Q z^4-z^4)/root Q z^5:=by field_simp [p.ne'] <;>ring
      _=_:=by rw [root4 Q zp];ring
lemma ampJetD(Q:ℝ){z:ℝ}(zp:0<z):HasDerivAt (ampD Q) (ampDD Q z) z:=by
 have p:=root_pos Q zp
 apply ((hasDerivAt_const z (Q^2)).div ((rootJet Q zp).pow 5) (pow_ne_zero _ p.ne')).congr_deriv
 unfold ampDD
 simp only [Pi.pow_apply]
 field_simp [p.ne'] <;>ring
lemma opticJet(Q:ℝ){z:ℝ}(zp:0<z):HasDerivAt (optic Q) (opticD Q z) z:=by
 have p:=amp_pos Q zp
 apply ((hasDerivAt_const z (1:ℝ)).div ((ampJet Q zp).pow 2) (pow_ne_zero _ p.ne')).congr_deriv
 unfold opticD
 simp only [Pi.pow_apply]
 field_simp [p.ne'] <;>ring
lemma opticSq(Q:ℝ){z:ℝ}(zp:0<z):optic Q z^2=1+Q^2/z^4:=by
 unfold optic amp
 calc (1/(z/root Q z)^2)^2=root Q z^4/z^4:=by field_simp [zp.ne',(root_pos Q zp).ne'] <;>ring
      _=_:=by rw [root4 Q zp];field_simp [zp.ne'] <;>ring
lemma optic_pos(Q:ℝ){z:ℝ}(zp:0<z):0<optic Q z:=by unfold optic;positivity [amp_pos Q zp]
lemma actual_optic(Q:ℝ){z:ℝ}(zp:0<z):optic Q z=sqrt (1+Q^2/z^4):=by
 apply (sq_eq_sq₀ (optic_pos Q zp).le (sqrt_nonneg _)).mp
 rw [opticSq Q zp,sq_sqrt (by positivity)]
lemma cancel_first(Q:ℝ){z:ℝ}(zp:0<z):2*ampD Q z*optic Q z+amp Q z*opticD Q z=0:=by
 unfold optic opticD;field_simp [(amp_pos Q zp).ne'] <;>ring
lemma actual_potential(Q:ℝ){z:ℝ}(zp:0<z):ampDD Q z= -amp Q z*optic Q z^2*potential Q z:=by
 rw [opticSq Q zp,show 1+Q^2/z^4=(z^4+Q^2)/z^4 by field_simp [zp.ne'] <;>ring]
 unfold ampDD amp potential
 rw [←root4 Q zp]
 field_simp [zp.ne',(root_pos Q zp).ne'] <;>ring
/-- Exact local wave transformation. x is the genuine optical
coordinate and u,v,w are actual value/first/second optical jets. -/
theorem actual_Liouville(Q ω:ℝ){z:ℝ}(zp:0<z)(x u v w:ℝ→ℝ)
 (X:∀s>0,HasDerivAt x (optic Q s) s)(U:∀t,HasDerivAt u (v t) t)(V:∀t,HasDerivAt v (w t) t):
 let g:=fun s=>amp Q s*u (x s)
 deriv (deriv g) z+ω^2*(1+Q^2/z^4)*g z=
 amp Q z*optic Q z^2*(w (x z)+(ω^2-potential Q z)*u (x z)):=by
 dsimp only
 have E:deriv (fun s=>amp Q s*u (x s))=ᶠ[𝓝 z](fun s=>ampD Q s*u (x s)+amp Q s*optic Q s*v (x s)):=by
   filter_upwards [Ioi_mem_nhds zp] with s sp
   have H:HasDerivAt (fun y=>amp Q y*u (x y)) (ampD Q s*u (x s)+amp Q s*(v (x s)*optic Q s)) s:=by
     simpa only [Function.comp_apply] using ((ampJet Q sp).fun_mul ((U (x s)).comp s (X s sp)))
   rw [H.deriv];ring
 have J:=((ampJetD Q zp).mul ((U (x z)).comp z (X z zp))).add
   (((ampJet Q zp).mul (opticJet Q zp)).mul ((V (x z)).comp z (X z zp)))
 rw [(J.congr_of_eventuallyEq E).deriv,←opticSq Q zp]
 calc _=ampDD Q z*u (x z)+(2*ampD Q z*optic Q z+amp Q z*opticD Q z)*v (x z)+amp Q z*optic Q z^2*w (x z)+ω^2*optic Q z^2*(amp Q z*u (x z)):=by simp only [Function.comp_apply,Pi.mul_apply];ring
      _=_:=by rw [cancel_first Q zp,actual_potential Q zp];ring
lemma inverse_optic {Q z:ℝ}(qp:0<Q)(zp:0<z):optic Q (Q/z)*(Q/z^2)=optic Q z:=by
 apply (sq_eq_sq₀ (by positivity [optic_pos Q (div_pos qp zp)]) (optic_pos Q zp).le).mp
 rw [mul_pow,opticSq Q (div_pos qp zp),opticSq Q zp]
 field_simp [qp.ne',zp.ne'] <;>ring
lemma inverse_potential {Q z:ℝ}(qp:0<Q)(zp:0<z):potential Q (Q/z)=potential Q z:=by
 unfold potential
 field_simp [qp.ne',zp.ne',show Q^2+z^4≠0 by positivity,show z^4+Q^2≠0 by positivity,show (Q/z)^4+Q^2≠0 by positivity] <;>ring
lemma true_barrier_max {Q z:ℝ}(qp:0<Q)(zp:0<z):0<potential Q z ∧ potential Q z≤5/(8*Q):=by
 constructor
 · unfold potential;positivity
 · unfold potential
   have h:2*Q*z^2≤z^4+Q^2:=by nlinarith [sq_nonneg (z^2-Q)]
   have h3:=pow_le_pow_left₀ (show 0≤2*Q*z^2 by positivity) h 3
   apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
   nlinarith only [h3]
lemma attained_barrier {Q:ℝ}(qp:0<Q):potential Q (sqrt Q)=5/(8*Q):=by
 unfold potential
 rw [show (sqrt Q)^6=((sqrt Q)^2)^3 by ring,show (sqrt Q)^4=((sqrt Q)^2)^2 by ring,sq_sqrt qp.le]
 field_simp [qp.ne'] <;>ring
#print axioms actual_Liouville
#print axioms inverse_optic
#print axioms inverse_potential
#print axioms true_barrier_max
#print axioms attained_barrier
end AdS5CFT4.Moduli.BIonOpticalScattering
