import AdS5CFT4.Localization.JanusStrip
/-! # Calibration of the axisymmetric AdS₄ slice in a warped Janus geometry
For a compact equivariant graph r(u,x,y), the full positive base-gradient
terms only increase area compared to the radial integrand on each strip
point. Here prove the radial calibration using a genuine primitive,
and exact equality for r²+u²=R². The supplied nonnegative gradient term
may be instantiated by the induced metric determinant, not by an RT
assumption for a different spacetime. -/
open Real MeasureTheory Set Matrix
noncomputable section
namespace AdS5CFT4.Localization.JanusHemisphere
def graph (a b p q r:ℝ):Matrix (Fin 3) (Fin 3) ℝ:=
  !![a*(1+p^2),a*p*q,a*p*r;
     a*q*p,b+a*q^2,a*q*r;
     a*r*p,a*r*q,b+a*r^2]
theorem graph_det (a b p q r:ℝ):(graph a b p q r).det=a*b^2*(1+p^2)+a^2*b*(q^2+r^2):=by
  simp [graph,Matrix.det_fin_three] <;>ring
theorem physical_graph {a b x:ℝ}(A:0< a)(B:0< b)(R:0≤ x)(p q r:ℝ):
    sqrt (a*x^2*(graph a b p q r).det)=a*b*x*sqrt (1+p^2+a/b*(q^2+r^2)):=by
  apply (sq_eq_sq₀ (sqrt_nonneg _) (by positivity)).mp
  rw [graph_det,sq_sqrt (by positivity)]
  rw [mul_pow,mul_pow,mul_pow,sq_sqrt (by positivity)]
  field_simp [B.ne'] <;>ring
def F(u r:ℝ):=sqrt (u^2+r^2)/u
def A(u r p h:ℝ):=r/u^2*sqrt (1+p^2+h)
def cal(u r p:ℝ):=r/u^2*(r-u*p)/sqrt (u^2+r^2)
theorem support {u r h:ℝ}(U:0< u)(R:0≤ r)(H:0≤ h)(p:ℝ):
    cal u r p≤ A u r p h:=by
  have L:0< sqrt (u^2+r^2):=sqrt_pos.mpr (by positivity)
  have Q:0≤ 1+p^2+h:=by positivity
  have S:(r-u*p)^2≤(u^2+r^2)*(1+p^2+h):=by
    nlinarith only [sq_nonneg (u+r*p),mul_nonneg (show 0≤ u^2+r^2 by positivity) H]
  have J:r-u*p≤ sqrt (u^2+r^2)*sqrt (1+p^2+h):=by
    by_cases B:0≤ r-u*p
    · apply (sq_le_sq₀ B (by positivity)).mp;rw [mul_pow,sq_sqrt (by positivity),sq_sqrt Q];exact S
    · nlinarith [mul_nonneg L.le (sqrt_nonneg (1+p^2+h))]
  unfold cal A;rw [mul_div_assoc]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact (div_le_iff₀ L).mpr (by simpa [mul_comm] using J)
theorem derivative {r:ℝ→ℝ}{u p:ℝ}(U:0< u)(D:HasDerivAt r p u):
    HasDerivAt (fun v ↦F v (r v)) (-cal u (r u) p) u:=by
  have H:0< u^2+r u^2:=by positivity
  have P:HasDerivAt (fun v ↦sqrt (v^2+r v^2)) (1/(2*sqrt (u^2+r u^2))*(2*u+2*r u*p)) u:=by
    convert (hasDerivAt_sqrt H.ne').comp u (((hasDerivAt_id u).pow 2).add (D.pow 2)) using 1
    · rfl
    · norm_num [id] <;>ring
  unfold F
  convert P.fun_div (hasDerivAt_id u) U.ne' using 1
  · rfl
  · unfold cal
    have S:sqrt (u^2+r u^2)^2=u^2+r u^2:=sq_sqrt H.le
    simp only [id_eq];field_simp [ne_of_gt (sqrt_pos.mpr H),U.ne'] <;>ring_nf <;>rw [show r u^2+u^2=u^2+r u^2 by ring,S] <;>ring
theorem finite {a b:ℝ}(A0:0< a)(AB:a≤ b)(r p h:ℝ→ℝ)
    (R:∀u∈Icc a b,0≤ r u)(H:∀u∈Icc a b,0≤ h u)
    (D:∀u∈Icc a b,HasDerivAt r (p u) u)
    (I:IntervalIntegrable (fun u ↦A u (r u) (p u) (h u)) volume a b)
    (K:IntervalIntegrable (fun u ↦cal u (r u) (p u)) volume a b):
    F a (r a)-F b (r b)≤∫u in a..b,A u (r u) (p u) (h u):=by
  have E:(∫u in a..b,-cal u (r u) (p u))=F b (r b)-F a (r a):=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u Hu ↦by
      rw [uIcc_of_le AB] at Hu
      exact derivative (A0.trans_le Hu.1) (D u Hu)) K.neg
  rw [intervalIntegral.integral_neg] at E
  calc F a (r a)-F b (r b)=(∫u in a..b,cal u (r u) (p u)):=by linarith
       _≤ _:=intervalIntegral.integral_mono_on AB K I (fun u Hu ↦support (A0.trans_le Hu.1) (R u Hu) (H u Hu) (p u))
theorem hemisphere {L u:ℝ}(U:0< u)(B:u<L):
    A u (sqrt (L^2-u^2)) (-u/sqrt (L^2-u^2)) 0=L/u^2:=by
  have Lpos:0<L:=U.trans B
  have P:0< L^2-u^2:=by nlinarith
  have S:0< sqrt (L^2-u^2):=sqrt_pos.mpr P
  have T:sqrt (L^2-u^2)^2=L^2-u^2:=sq_sqrt P.le
  have Q:sqrt (1+(-u/sqrt (L^2-u^2))^2+0)=L/sqrt (L^2-u^2):=by
    apply (sq_eq_sq₀ (sqrt_nonneg _) (by positivity)).mp
    rw [sq_sqrt (by positivity),div_pow,T];field_simp [P.ne',S.ne'] <;>rw [T] <;>ring
  rw [A,Q];field_simp [S.ne',U.ne']
#print axioms graph_det
#print axioms physical_graph
#print axioms finite
#print axioms hemisphere
end AdS5CFT4.Localization.JanusHemisphere
