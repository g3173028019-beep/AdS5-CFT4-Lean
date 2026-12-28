import AdS5CFT4.Moduli.RGDiskGreen
import Mathlib.Analysis.SpecialFunctions.Sqrt
/-! Actual change from Cartesian transverse ℝ²×ℝ⁴ to the n=2
Coulomb-distribution ellipsoidal chart, followed by all ten-dimensional
metric coefficients. Here L⁴H_disk is the decoupled warp of the
measured disk integral. x³=v=r²/(r²+a²), T=diag(x²,x²,x⁻¹,...,x⁻¹).
We match the metric of the SL6 scalar uplift itself; the full RR
five-form reduction is a separate question. -/
noncomputable section
namespace AdS5CFT4.Moduli.RGWall.Disk
open Real
def Dshape(a r t:ℝ):ℝ:=r^2+a^2*cos t^2
def Ucoord(a r t:ℝ):ℝ:=sqrt (r^2+a^2)*sin t
def Wcoord(r t:ℝ):ℝ:=r*cos t
def U_r(a r t:ℝ):ℝ:=r/sqrt (r^2+a^2)*sin t
def U_t(a r t:ℝ):ℝ:=sqrt (r^2+a^2)*cos t
def W_r(t:ℝ):ℝ:=cos t
def W_t(r t:ℝ):ℝ:= -r*sin t
theorem coordinate_jets {a r:ℝ}(rp:0<r)(t:ℝ):
    HasDerivAt (fun v=>Ucoord a v t) (U_r a r t) r ∧
    HasDerivAt (Ucoord a r) (U_t a r t) t ∧
    HasDerivAt (fun v=>Wcoord v t) (W_r t) r ∧
    HasDerivAt (Wcoord r) (W_t r t) t:=by
  have d:HasDerivAt (fun v=>v^2+a^2) (2*r) r:=by simpa using (hasDerivAt_pow 2 r).add_const (a^2)
  refine ⟨?_,?_,?_,?_⟩
  · apply (((d.sqrt (by positivity : r^2+a^2≠0))).mul_const (sin t)).congr_deriv <;> unfold U_r <;> ring
  · exact (hasDerivAt_sin t).const_mul _
  · simpa [Wcoord,W_r] using (hasDerivAt_id r).mul_const (cos t)
  · unfold Wcoord W_t;convert (hasDerivAt_cos t).const_mul r using 1 <;>ring
theorem actual_radial_angular {a r:ℝ}(rp:0<r)(t:ℝ):
    U_r a r t^2+W_r t^2=Dshape a r t/(r^2+a^2) ∧
    U_r a r t*U_t a r t+W_r t*W_t r t=0 ∧
    U_t a r t^2+W_t r t^2=Dshape a r t:=by
  have q:0<r^2+a^2:=by positivity
  have sc:=cos_sq_add_sin_sq t
  unfold U_r U_t W_r W_t Dshape
  constructor
  · rw [mul_pow,div_pow,sq_sqrt q.le]
    field_simp [q.ne'];linear_combination r^2*sc
  · constructor
    · field_simp [show sqrt (r^2+a^2)≠0 by positivity];ring
    · rw [mul_pow,mul_pow,sq_sqrt q.le]
      linear_combination r^2*sc
def Δ(x t:ℝ):ℝ:=x^2*sin t^2+cos t^2/x
def E(L a r x:ℝ):ℝ:=(r^2+a^2)*x^2/L^2
def properRJet(L a r x:ℝ):ℝ:=L/sqrt ((r^2+a^2)*x)
theorem positive_delta {x:ℝ}(xp:0<x)(t:ℝ):0<Δ x t:=by
  unfold Δ
  by_cases c:cos t=0
  · have e:sin t^2=1:=by have sc:=cos_sq_add_sin_sq t;rw [c] at sc;nlinarith
    rw [c,e];positivity
  · positivity
theorem real_delta_factor {a r x:ℝ}(rp:0<r)(xp:0<x)(rel:x^3*(r^2+a^2)=r^2)(t:ℝ):
    Dshape a r t=(r^2+a^2)*x*Δ x t ∧
      r=x*sqrt ((r^2+a^2)*x):=by
  constructor
  · symm
    calc (r^2+a^2)*x*Δ x t=(r^2+a^2)*x^3*sin t^2+(r^2+a^2)*cos t^2:=by unfold Δ;field_simp [xp.ne'] <;>ring
      _=r^2*sin t^2+(r^2+a^2)*cos t^2:=by linear_combination sin t^2*rel
      _=Dshape a r t:=by unfold Dshape;linear_combination r^2*cos_sq_add_sin_sq t
  · have s:0<sqrt ((r^2+a^2)*x):=by positivity
    have e:(x*sqrt ((r^2+a^2)*x))^2=r^2:=by rw [mul_pow,sq_sqrt (by positivity)];linear_combination rel
    nlinarith [sq_nonneg (r-x*sqrt ((r^2+a^2)*x)),mul_pos xp s]
theorem raw_warp {L a r t:ℝ}(lp:0<L)(ap:0<a)(rp:0<r)(sp:0≤sin t)(cp:0<cos t):
    L^4*diskGreen a (Ucoord a r t) (Wcoord r t)=L^4/(r^2*Dshape a r t):=by
  unfold Ucoord Wcoord Dshape;rw [ellipsoid_green ap rp sp cp];ring
/-- The five external metric block, ellipsoidal dr², θ², plane S¹
and orthogonal S³ coefficients exactly match the SL6 uplift ansatz
at every nonsingular positive chart radius. -/
theorem actual_metric_dictionary {L a r x t:ℝ}(lp:0<L)(ap:0<a)(rp:0<r)(xp:0<x)(rel:x^3*(r^2+a^2)=r^2)
    (sp:0≤sin t)(cp:0<cos t):
    let H:=L^4*diskGreen a (Ucoord a r t) (Wcoord r t)
    H^(-1/2:ℝ)=sqrt (Δ x t)*E L a r x ∧
    sqrt H*(U_r a r t^2+W_r t^2)=sqrt (Δ x t)*properRJet L a r x^2 ∧
    sqrt H*(U_t a r t^2+W_t r t^2)=L^2/sqrt (Δ x t)*(cos t^2/x^2+x*sin t^2) ∧
    sqrt H*(Ucoord a r t)^2=L^2/sqrt (Δ x t)*sin t^2/x^2 ∧
    sqrt H*(Wcoord r t)^2=L^2/sqrt (Δ x t)*x*cos t^2:=by
  dsimp only
  rw [raw_warp lp ap rp sp cp]
  have dp:0<Dshape a r t:=by unfold Dshape;positivity
  have hpos:0<L^4/(r^2*Dshape a r t):=by positivity
  have sq: sqrt (L^4/(r^2*Dshape a r t))=L^2/(r*sqrt (Dshape a r t)):=by
    rw [sqrt_div (by positivity),show L^4=(L^2)^2 by ring,sqrt_sq (by positivity),sqrt_mul (sq_nonneg _),sqrt_sq rp.le]
  have minus:(L^4/(r^2*Dshape a r t))^(-1/2:ℝ)=(sqrt (L^4/(r^2*Dshape a r t)))⁻¹:=by rw [show (-1/2:ℝ)= -(1/2) by norm_num,rpow_neg hpos.le,←sqrt_eq_rpow]
  rw [minus,sq]
  have f:=real_delta_factor rp xp rel t
  let S:=sqrt ((r^2+a^2)*x)
  have Spos:0<S:=by unfold S;positivity
  have SS:S^2=(r^2+a^2)*x:=sq_sqrt (by positivity)
  have dpos:0<sqrt (Δ x t):=sqrt_pos.2 (positive_delta xp t)
  have sqd:sqrt (Dshape a r t)=S*sqrt (Δ x t):=by rw [f.1,sqrt_mul (by positivity)]
  have rs:r=x*S:=f.2
  have RS:r*S=(r^2+a^2)*x^2:=by
    calc r*S=x*S^2:=by linear_combination S*rs
      _=_:=by rw [SS];ring
  have denom:r*(S*sqrt (Δ x t))=(r^2+a^2)*x^2*sqrt (Δ x t):=by rw [←mul_assoc,RS]
  rw [sqd,denom,(actual_radial_angular rp t).1,(actual_radial_angular rp t).2.2]
  unfold E properRJet Ucoord Wcoord
  rw [f.1,mul_pow,sq_sqrt (by positivity : 0≤r^2+a^2)]
  have dn:(sqrt (Δ x t))^2=Δ x t:=sq_sqrt (positive_delta xp t).le
  have nz:r^2+a^2≠0:=by positivity
  have Sz:sqrt ((r^2+a^2)*x)≠0:=Spos.ne'
  refine ⟨?_,?_,?_,?_ ,?_⟩
  · field_simp [lp.ne',nz,xp.ne',dpos.ne'] <;>ring
  · rw [div_pow,sq_sqrt (by positivity : 0≤(r^2+a^2)*x)]
    field_simp [lp.ne',nz,xp.ne',dpos.ne']
    rw [dn] <;>ring
  · field_simp [lp.ne',nz,xp.ne',dpos.ne'];unfold Δ;field_simp [xp.ne'] <;>ring
  · field_simp [lp.ne',nz,xp.ne',dpos.ne'] <;>ring
  · rw [mul_pow]
    field_simp [lp.ne',nz,xp.ne',dpos.ne']
    linear_combination -rel
#print axioms coordinate_jets
#print axioms actual_radial_angular
#print axioms actual_metric_dictionary
end AdS5CFT4.Moduli.RGWall.Disk
