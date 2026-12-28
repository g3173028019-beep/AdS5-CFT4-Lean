import AdS5CFT4.Moduli.D5RankWallMixedJet
noncomputable section
open Real MeasureTheory
namespace AdS5CFT4.Moduli.D5RankWallMixed
abbrev Par:=Fin 3→ℝ
def parNorm(v:Par):ℝ:=-(v 0)^2+(v 1)^2+(v 2)^2
/-- dchi and *dY=(-V,U) in oriented unit S² frame. Mixed gauge
components are z times the coordinate fieldstrength. -/
def modeGraph(z Y U V x xp:ℝ)(dx:Par):P:=![dx 0*Y,dx 1*Y,dx 2*Y,xp*Y,x*U/z,x*V/z]
def modeGauge(z U V bp:ℝ)(db:Par):H:=![-z*db 0*V,z*db 0*U,-z*db 1*V,z*db 1*U,-z*db 2*V,z*db 2*U,-z*bp*V,z*bp*U]
def modeA(q a xp b px:ℝ):ℝ:=(px+xp^2/c q+(a*b)^2/c q)/2+a*xp*b/c q
def modeB(q z x bp pb:ℝ):ℝ:=x^2/(2*c q*z^2)+z^2*(pb+bp^2/c q)/2+x*bp/c q

theorem actual_mode_point(q a:ℝ){z:ℝ}(hz:0<z)(Y U V x xp b bp:ℝ)(dx db:Par):
    let p:=modeGraph z Y U V x xp dx
    let h:=modeGauge z U V bp db
    let w:= -a*b*Y
    qDBI q p h w-wedge p h w=
     modeA q a xp b (parNorm dx)*Y^2+modeB q z x bp (parNorm db)*(U^2+V^2):=by
  dsimp only
  rw [actual_quad]
  norm_num [pn,hn,wedge,modeGraph,modeGauge,modeA,modeB,parNorm]
  field_simp [(cp q).ne',hz.ne'] <;>ring

def radialRaw(q z a x xp b bp px pb:ℝ):ℝ:=
 (px+xp^2/c q+a*x^2/(c q*z^2))/(2*z^4)+a*(pb+bp^2/c q)/(2*z^2)+
 a^2*b^2/(2*c q*z^4)+a*(xp*b+x*bp)/(c q*z^4)
/-- Integration with actual round harmonic and coexact derivative norm.
Abstract measured harmonic input: ∫Y²=1 and ∫|dY|²=a. -/
theorem actual_measured_mode {Ω:Type*}[MeasurableSpace Ω](μ:Measure Ω)
 (Y U V:Ω→ℝ)(q a:ℝ){z:ℝ}(hz:0<z)(x xp b bp:ℝ)(dx db:Par)
 (hy:Integrable (fun o=>Y o^2) μ)(hg:Integrable (fun o=>U o^2+V o^2) μ)
 (ny:(∫o,Y o^2 ∂μ)=1)(ng:(∫o,U o^2+V o^2 ∂μ)=a):
 (∫o,(qDBI q (modeGraph z (Y o) (U o) (V o) x xp dx)
   (modeGauge z (U o) (V o) bp db) (-a*b*Y o)-wedge (modeGraph z (Y o) (U o) (V o) x xp dx)
   (modeGauge z (U o) (V o) bp db) (-a*b*Y o))/z^4 ∂μ)=
 radialRaw q z a x xp b bp (parNorm dx) (parNorm db):=by
 simp_rw [actual_mode_point q a hz]
 rw [integral_div,integral_add (hy.const_mul _) (hg.const_mul _),integral_const_mul,integral_const_mul,ny,ng]
 unfold radialRaw modeA modeB
 field_simp [(cp q).ne',hz.ne'] <;>ring

def bulkDensity(q z a x xp b bp px pb:ℝ):ℝ:=
 (px+xp^2/c q+a*x^2/(c q*z^2))/(2*z^4)+a*(pb+bp^2/c q)/(2*z^2)+
 a^2*b^2/(2*c q*z^4)+4*a*x*b/(c q*z^5)
def mixedBoundary(q a:ℝ)(x b:ℝ→ℝ)(z:ℝ):ℝ:=a*x z*b z/(c q*z^4)
theorem actual_boundary_jet(q a:ℝ){z:ℝ}(hz:0<z)(x b:ℝ→ℝ)(xp bp:ℝ)
 (hx:HasDerivAt x xp z)(hb:HasDerivAt b bp z):
 HasDerivAt (mixedBoundary q a x b)
  (a*(xp*b z+x z*bp)/(c q*z^4)-4*a*x z*b z/(c q*z^5)) z:=by
 have N:=((hx.mul hb).const_mul a).div ((hasDerivAt_pow 4 z).const_mul (c q))
   (mul_ne_zero (cp q).ne' (pow_ne_zero _ hz.ne'))
 convert N using 1
 · funext t;unfold mixedBoundary;change a*x t*b t/(c q*t^4)=a*(x t*b t)/(c q*t^4);ring
 · simp only [Pi.mul_apply, Nat.cast_ofNat, Nat.reduceSub];field_simp [(cp q).ne',hz.ne'] <;>ring

theorem actual_bulk_boundary(q a:ℝ){z:ℝ}(hz:0<z)(x b:ℝ→ℝ)(xp bp px pb:ℝ)
 (hx:HasDerivAt x xp z)(hb:HasDerivAt b bp z):
 radialRaw q z a (x z) xp (b z) bp px pb=bulkDensity q z a (x z) xp (b z) bp px pb+
 deriv (mixedBoundary q a x b) z:=by
 rw [(actual_boundary_jet q a hz x b xp bp hx hb).deriv]
 unfold radialRaw bulkDensity;ring
#print axioms actual_mode_point
#print axioms actual_measured_mode
#print axioms actual_boundary_jet
#print axioms actual_bulk_boundary
end AdS5CFT4.Moduli.D5RankWallMixed
