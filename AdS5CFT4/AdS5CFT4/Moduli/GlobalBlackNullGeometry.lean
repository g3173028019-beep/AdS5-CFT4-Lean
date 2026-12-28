import AdS5CFT4.Moduli.GlobalNullDoublePhysical
import AdS5CFT4.Moduli.D3GlobalRicci

/-! Geometry of the global Schwarzschild-AdS5 Einstein solution times
a round S5 of the same radius L. The product uplift is the classical
Freund--Rubin background input; we reuse the independently verified
5d spherical Einstein metric. In y=(r/L)^2 and dimensionless global
time the true static-chart exterior pair follows from the original
ingoing metric, not from an effective potential assumed in advance.
The two angular directions are actual great circles of S3 and S5.
-/
noncomputable section
namespace AdS5CFT4.Moduli.GlobalBlackNull
open Real Matrix
open scoped BigOperators
open Black.Ix

def lapse (μ y:ℝ):ℝ:=1+y-μ/y
def radius (L y:ℝ):ℝ:=L*sqrt y
def radiusRate (L y dy:ℝ):ℝ:=L*dy/(2*sqrt y)

theorem radius_jet {L y:ℝ}(yp:0<y):
    HasDerivAt (radius L) (radiusRate L y 1) y:=by
  apply ((hasDerivAt_sqrt yp.ne').const_mul L).congr_deriv
  unfold radiusRate
  ring

theorem actual_lapse {L y:ℝ}(Lp:0<L)(yp:0<y)(μ:ℝ):
    Global.F L (μ*L^2) (radius L y)=lapse μ y:=by
  unfold Global.F radius lapse
  rw [mul_pow,Real.sq_sqrt yp.le]
  field_simp [Lp.ne',yp.ne'] <;>ring

def efJet (L μ y dt dy dφ:ℝ):Black.Ix→ℝ
  | v => L*dt+radiusRate L y dy/lapse μ y
  | r => radiusRate L y dy
  | x i => if i=0 then dφ else 0

def actualProductPair (L μ y dt dy dφ dψ:ℝ):ℝ:=
    Black.sum5 (fun i => Black.sum5 (fun j =>
      Black.metric 1 (radius L y) (Global.F L (μ*L^2) (radius L y)) i j*
      efJet L μ y dt dy dφ i*efJet L μ y dt dy dφ j)) + L^2*dψ^2

theorem static_pair {L μ y:ℝ}(Lp:0<L)(yp:0<y)(hp:0<lapse μ y)
    (dt dy dφ dψ:ℝ):
    actualProductPair L μ y dt dy dφ dψ=
      L^2*(-lapse μ y*dt^2+dy^2/(4*y*lapse μ y)+y*dφ^2+dψ^2):=by
  unfold actualProductPair
  rw [actual_lapse Lp yp]
  simp [Black.sum5,Black.metric,efJet,Fin.sum_univ_three,radius,radiusRate,
    mul_pow,Real.sq_sqrt yp.le]
  field_simp [yp.ne',hp.ne',(sqrt_pos.2 yp).ne']
  ring_nf
  rw [Real.sq_sqrt yp.le]
  ring

def lag (μ y dt dy dφ dψ:ℝ):ℝ:=
    (-lapse μ y*dt^2+dy^2/(4*y*lapse μ y)+y*dφ^2+dψ^2)/2

theorem actual_lag {L μ y:ℝ}(Lp:0<L)(yp:0<y)(hp:0<lapse μ y)
    (dt dy dφ dψ:ℝ):
    actualProductPair L μ y dt dy dφ dψ/(2*L^2)=lag μ y dt dy dφ dψ:=by
  rw [static_pair Lp yp hp]
  unfold lag
  field_simp [Lp.ne',yp.ne',hp.ne']

def pT (μ y dt:ℝ):ℝ:= -lapse μ y*dt
def p3 (y dφ:ℝ):ℝ:=y*dφ
def p5 (dψ:ℝ):ℝ:=dψ
def pY (μ y dy:ℝ):ℝ:=dy/(4*y*lapse μ y)

theorem pT_jet (μ y dt dy dφ dψ:ℝ):
    HasDerivAt (fun t ↦ lag μ y t dy dφ dψ) (pT μ y dt) dt:=by
  have A:=((hasDerivAt_id dt).pow 2).const_mul (-lapse μ y)
  have H:=(((A.add_const (dy^2/(4*y*lapse μ y))).add_const (y*dφ^2)).add_const (dψ^2)).div_const 2
  apply H.congr_deriv
  unfold pT;simp;ring

theorem p3_jet (μ y dt dy dφ dψ:ℝ):
    HasDerivAt (fun v ↦ lag μ y dt dy v dψ) (p3 y dφ) dφ:=by
  have A:=((hasDerivAt_id dφ).pow 2).const_mul y
  have H:=((A.const_add (-lapse μ y*dt^2+dy^2/(4*y*lapse μ y))).add_const (dψ^2)).div_const 2
  apply H.congr_deriv
  unfold p3;simp;ring

theorem p5_jet (μ y dt dy dφ dψ:ℝ):
    HasDerivAt (fun v ↦ lag μ y dt dy dφ v) (p5 dψ) dψ:=by
  have H:=(((hasDerivAt_id dψ).pow 2).const_add
    (-lapse μ y*dt^2+dy^2/(4*y*lapse μ y)+y*dφ^2)).div_const 2
  apply H.congr_deriv
  unfold p5;simp

theorem pY_jet (μ y dt dy dφ dψ:ℝ):
    HasDerivAt (fun v ↦ lag μ y dt v dφ dψ) (pY μ y dy) dy:=by
  have A:=(((hasDerivAt_id dy).pow 2).div_const (4*y*lapse μ y)).const_add (-lapse μ y*dt^2)
  have H:=((A.add_const (y*dφ^2)).add_const (dψ^2)).div_const 2
  apply H.congr_deriv
  unfold pY;simp;ring

def lapseD(μ y:ℝ):ℝ:=1+μ/y^2

theorem lapse_jet (μ:ℝ){y:ℝ}(yn:y≠0):
    HasDerivAt (lapse μ) (lapseD μ y) y:=by
  have P:=(hasDerivAt_id y).const_add 1
  have Q:=(hasDerivAt_const y μ).div (hasDerivAt_id y) yn
  apply (P.fun_sub Q).congr_deriv
  unfold lapseD;simp;ring

/-- Exact radial-position derivative of the original action for a
circular orbit with dy=0, retaining independently varied y. -/
def circularForce(μ y dt dφ:ℝ):ℝ:=(-lapseD μ y*dt^2+dφ^2)/2

theorem circular_radial_jet (μ:ℝ){y:ℝ}(yn:y≠0)(dt dφ dψ:ℝ):
    HasDerivAt (fun w ↦ lag μ w dt 0 dφ dψ) (circularForce μ y dt dφ) y:=by
  have A:=(lapse_jet μ yn).const_mul (-dt^2)
  have B:=(hasDerivAt_id y).mul_const (dφ^2)
  have H:=((A.fun_add B).add_const (dψ^2)).div_const 2
  convert H using 1
  · funext w;unfold lag;simp;ring
  · unfold circularForce;simp;ring

#print axioms static_pair
#print axioms actual_lag
#print axioms circular_radial_jet
end AdS5CFT4.Moduli.GlobalBlackNull
