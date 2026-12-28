import AdS5CFT4.Moduli.TrailingSurfaceGravity
/-! Polarized fluctuations are *off-shell variations* of the same
four spatial/temporal components in the original Nambu–Goto area.
The two second derivatives are taken before the trailing profile is
inserted. Their ratio is then independent of the radius, not a
horizon-membrane guess. -/
noncomputable section
namespace AdS5CFT4.Moduli.Trailing
open Matrix Finset Real Filter Black
open scoped Topology
def perturb(t p q:ℝ):Matrix (Fin 2) (Fin 2) ℝ:=!![t^2*p^2,t^2*p*q;t^2*p*q,t^2*q^2]
def transArea(L H r β s p q t:ℝ):ℝ:=sqrt (-((induced L H r β s)+B L r • perturb t p q).det)
def longArea(L H r β s p q t:ℝ):ℝ:=tensionlessArea L H r (β+t*p) (s+t*q)
def perpQ(B F β s p q:ℝ):ℝ:=B*(-B*s^2*p^2+2*(1+B*β*s)*p*q+(F-B*β^2)*q^2)
def linQ(B F β s p q:ℝ):ℝ:=B*(s*p+(β+F*s)*q)
def bareQ(B F p q:ℝ):ℝ:=B*(2*p*q+F*q^2)
theorem off_shell_T(L H r β s p q t:ℝ):
    transArea L H r β s p q t=sqrt (radicand L H r β s+t^2*perpQ (B L r) (lapse L H r) β s p q):=by
  rw [transArea,genuine,Matrix.det_fin_two];congr 1;simp [perturb,Matrix.add_apply,Matrix.smul_apply,radicand,perpQ];ring
theorem off_shell_L(L H r β s p q t:ℝ):
    longArea L H r β s p q t=sqrt (radicand L H r β s+
      2*t*linQ (B L r) (lapse L H r) β s p q+t^2*bareQ (B L r) (lapse L H r) p q):=by
  rw [longArea,tensionlessArea,determinant];congr 1;unfold radicand linQ bareQ;ring
def rootJet(D A W t:ℝ):ℝ:=sqrt (D+2*t*A+t^2*W)
theorem root_first {D A W t:ℝ}(pos:0<D+2*t*A+t^2*W):
    HasDerivAt (rootJet D A W) ((A+t*W)/rootJet D A W t) t:=by
  have h:=((((hasDerivAt_id t).const_mul 2).mul_const A).const_add D).add (((hasDerivAt_id t).pow 2).mul_const W)
  apply (h.sqrt pos.ne').congr_deriv
  change (2*1*A+(2:ℝ)*t^(2-1)*1*W)/(2*rootJet D A W t)=_
  simp only [Nat.reduceSub,pow_one,mul_one];ring
theorem root_second {D:ℝ}(h:0<D)(A W:ℝ):
    deriv (deriv (rootJet D A W)) 0=W/sqrt D-A^2/(D*sqrt D):=by
  have d0:HasDerivAt (rootJet D A W) (A/sqrt D) 0:=by simpa [rootJet] using root_first (D:=D) (A:=A) (W:=W) (t:=0) (by simpa using h)
  have de:deriv (rootJet D A W)=ᶠ[𝓝 0] fun t↦(A+t*W)/rootJet D A W t:=by
    have c:Continuous (fun t:ℝ↦D+2*t*A+t^2*W):=by fun_prop
    have pos:0<D+2*(0:ℝ)*A+0^2*W:=by simpa using h
    have ev : ∀ᶠ t in 𝓝 (0:ℝ), 0<D+2*t*A+t^2*W := c.continuousAt (lt_mem_nhds pos)
    filter_upwards [ev] with t ht;exact (root_first ht).deriv
  have hroot:rootJet D A W 0≠0:=by simpa [rootJet] using (sqrt_pos_of_pos h).ne'
  rw [de.deriv_eq]
  convert ((((hasDerivAt_id (0:ℝ)).mul_const W).const_add A).div d0 hroot).deriv using 1 <;> try rfl
  symm
  simp only [rootJet,zero_mul,zero_pow (by decide:2≠0),add_zero,mul_one,one_mul,id_eq,one_div,sq_sqrt h.le]
  field_simp [h.ne',(sqrt_pos_of_pos h).ne'] <;> ring_nf <;> simp [sq_sqrt h.le,Real.sq_sqrt h.le] <;> nlinarith [sq_sqrt h.le]

theorem transverse_hessian {L H r β s:ℝ}(tim:0<radicand L H r β s)(p q:ℝ):
    deriv (deriv (transArea L H r β s p q)) 0=
      perpQ (B L r) (lapse L H r) β s p q/sqrt (radicand L H r β s):=by
  have e:transArea L H r β s p q=rootJet (radicand L H r β s) 0 (perpQ (B L r) (lapse L H r) β s p q):=by
    funext t;rw [off_shell_T];simp [rootJet]
  rw [e,root_second tim];simp
theorem longitudinal_hessian {L H r β s:ℝ}(tim:0<radicand L H r β s)(p q:ℝ):
    deriv (deriv (longArea L H r β s p q)) 0=
      deriv (deriv (transArea L H r β s p q)) 0/radicand L H r β s:=by
  rw [show longArea L H r β s p q=rootJet (radicand L H r β s) (linQ (B L r) (lapse L H r) β s p q) (bareQ (B L r) (lapse L H r) p q) from funext (off_shell_L _ _ _ _ _ _ _),
      root_second tim,transverse_hessian tim]
  field_simp [tim.ne',(sqrt_pos_of_pos tim).ne'];unfold linQ bareQ perpQ radicand;ring
theorem exact_polarizations {L H r β:ℝ}(hL:0<L)(hH:0<H)(hr:0<r)(speed:β^2<1)(p q:ℝ):
    deriv (deriv (longArea L H r β (slope L H β r) p q)) 0=
      deriv (deriv (transArea L H r β (slope L H β r) p q)) 0/(1-β^2):=by
  have e:=(regular hL hH hr β).1
  rw [longitudinal_hessian (by rw [e];linarith),e]
#print axioms transverse_hessian
#print axioms exact_polarizations
end AdS5CFT4.Moduli.Trailing
