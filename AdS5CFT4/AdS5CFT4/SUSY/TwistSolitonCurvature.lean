import AdS5CFT4.SUSY.TwistSolitonMetricJet
/-! Full five-dimensional coordinate Ricci tensor for the spatial
cigar metric, in terms of the actual diagonal metric first and
second jets. There is one timelike direction among the three
flat warped coordinates. The capped circle and radial direction
are both spacelike. -/
noncomputable section
open Real Matrix BigOperators
namespace AdS5CFT4.SUSY.SpatialSoliton
abbrev Ix:=Fin 5
def rd:Ix:=4
def δ(i j:Ix):ℝ:=if i=j then 1 else 0
def Γ(g dg:Ix→ℝ)(a b c:Ix):ℝ:=
 (δ a c*δ b rd*dg a+δ a b*δ c rd*dg a-δ b c*δ a rd*dg b)/(2*g a)
def DΓ(g dg ddg:Ix→ℝ)(a b c:Ix):ℝ:=
 (δ a c*δ b rd*ddg a+δ a b*δ c rd*ddg a-δ b c*δ a rd*ddg b)/(2*g a)-
 (δ a c*δ b rd*dg a+δ a b*δ c rd*dg a-δ b c*δ a rd*dg b)*dg a/(2*(g a)^2)
def Ric(g dg ddg:Ix→ℝ)(b c:Ix):ℝ:=
 (∑a:Ix,(δ a rd*DΓ g dg ddg a b c-δ c rd*DΓ g dg ddg a b a))+
 (∑a:Ix,∑d:Ix,(Γ g dg a a d*Γ g dg d b c-Γ g dg a c d*Γ g dg d b a))
lemma g_nonzero{L r k:ℝ}(hL:0<L)(hr:0<r)(hk:0<k)(i:Ix):gDiag L r k i≠0:=by
 fin_cases i<;>simp [gDiag,hL.ne',hr.ne',hk.ne',pow_ne_zero]
theorem actual_connection_jet{L Q r:ℝ}(hL:0<L)(hQ:0<Q)(hr:r0 L Q<r)(a b c:Ix):
 HasDerivAt (fun t:ℝ=>Γ (gDiag L t (K L (r0 L Q) t))
      (dgDiag L t (K L (r0 L Q) t) (DK L (r0 L Q) t)) a b c)
 (DΓ (gDiag L r (K L (r0 L Q) r))
      (dgDiag L r (K L (r0 L Q) r) (DK L (r0 L Q) r))
      (ddgDiag L r (K L (r0 L Q) r) (DK L (r0 L Q) r) (DDK L (r0 L Q) r)) a b c) r:=by
 have H0:0<r0 L Q:=by unfold r0;positivity
 have HR:=lt_trans H0 hr
 have HK:0<K L (r0 L Q) r:=by unfold K;exact mul_pos (by positivity) (f_pos H0 hr)
 have Da:=metric_ddg hL hQ hr a
 have Db:=metric_ddg hL hQ hr b
 have Dg:=metric_dg hL hQ hr a
 have E:=(((Da.const_mul (δ a c*δ b rd)).add (Da.const_mul (δ a b*δ c rd))).sub
               (Db.const_mul (δ b c*δ a rd))).div (Dg.const_mul 2)
      (mul_ne_zero (by norm_num) (g_nonzero hL HR HK a))
 convert E using 1
 · funext t;rfl
 · unfold DΓ
   simp only [Pi.add_apply,Pi.sub_apply,Pi.mul_apply]
   field_simp [g_nonzero hL HR HK a] <;>ring
def baseR(r kp kpp:ℝ):ℝ:= -kpp/2-3*kp/(2*r)
def flatR(r k kp:ℝ):ℝ:= -kp/r-2*k/r^2
def ricRead(L r k kp kpp:ℝ)(b c:Ix):ℝ:=
 if b=c then gDiag L r k b*(if b=3 ∨ b=4 then baseR r kp kpp else flatR r k kp) else 0
#print axioms actual_connection_jet
end AdS5CFT4.SUSY.SpatialSoliton
