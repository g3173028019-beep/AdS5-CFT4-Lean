import AdS5CFT4.Gauge.EguchiEinstein
/-! Absolute finite-cutoff Brown--York energy of the original
biaxial Eguchi-Hanson lens soliton. Use the same outward-normal
and standard Einstein counterterm sign as the independent global
AdS5 Casimir computation (positive 3πL²/(32G) for the covering S3).
Intrinsic cutoff Ricci is recomputed from the actual Berger bracket,
not replaced with a round sphere before taking the UV limit. -/
noncomputable section
namespace AdS5CFT4.Gauge.Eguchi
open Real
open scoped BigOperators
def cutoffK(L a r:ℝ)(i:Ix):ℝ:=
  η i*(frameCoeff L a r i)^2*(W L a r/2)*deriv (fun x=>(frameScale L a x i)^2) r
theorem actual_cutoffK {L a r:ℝ}(lp:0<L)(ap:0<a)(rp:a<r)(i:Ix)(hi:i≠4):
    cutoffK L a r i=η i*q L a r i:=by
  unfold cutoffK frameCoeff q
  rw [((actual_scale_jet lp ap rp i hi).fun_pow 2).deriv]
  norm_num
  field_simp [(frameScale_pos ap rp i (L:=L)).ne'] <;>ring
def Ktrace(L a r:ℝ):ℝ:=qsum (q L a r)
def intrinsicRic(a r:ℝ)(i j:Ix):ℝ:=ric 0 0 (u a r) (v a r) 0 0 i j
def intrinsicR(a r:ℝ):ℝ:= -intrinsicRic a r 0 0+intrinsicRic a r 1 1+intrinsicRic a r 2 2+intrinsicRic a r 3 3
def intrinsicG00(a r:ℝ):ℝ:=intrinsicRic a r 0 0+intrinsicR a r/2
theorem intrinsic_curvature {a r:ℝ}(ap:0<a)(rp:a<r):
    intrinsicRic a r 0 0=0 ∧ intrinsicG00 a r=(4-f a r)/r^2:=by
  unfold intrinsicG00 intrinsicR intrinsicRic
  simp_rw [actual_Ricci]
  norm_num [diagRic,qsum]
  rw [(curvature_angular_sq ap rp).1,(curvature_angular_sq ap rp).2]
  ring
def BYdensity(L a G r:ℝ):ℝ:=
  (-cutoffK L a r 0-Ktrace L a r+3/L+L/2*intrinsicG00 a r)/(8*π*G)
theorem actual_BYdensity {L a G r:ℝ}(lp:0<L)(ap:0<a)(rp:a<r):
    BYdensity L a G r=(3/L-W L a r/r*(3+2*a^4/(r^4*f a r))+
      L/2*((4-f a r)/r^2))/(8*π*G):=by
  unfold BYdensity Ktrace
  rw [actual_cutoffK lp ap rp 0 (by decide),(intrinsic_curvature ap rp).2]
  unfold qsum q A η
  norm_num
  have F:=fpos ap rp
  have R:=ap.trans rp
  have A:(3+2*a^4/(r^4*f a r))=1+2/f a r:=by
    field_simp [R.ne',F.ne']
    unfold f
    field_simp [R.ne'] <;>ring
  rw [A]
  field_simp [R.ne',F.ne',(gpos L r).ne'] <;>ring
def wbar(L a r:ℝ):ℝ:=sqrt ((1+L^2/r^2)*f a r)
theorem wbar_pos {L a r:ℝ}(ap:0<a)(rp:a<r):0<wbar L a r:=by unfold wbar;positivity [fpos ap rp]
theorem measured_W {L a r:ℝ}(lp:0<L)(ap:0<a)(rp:a<r):
    W L a r=r/L*wbar L a r:=by
  have R:=ap.trans rp
  unfold W wbar g
  have P:f a r*(1+r^2/L^2)=(r/L)^2*((1+L^2/r^2)*f a r):=by field_simp [lp.ne',R.ne'] <;>ring
  rw [P,sqrt_mul (sq_nonneg _),sqrt_sq (by positivity)]
def qReg(L a r:ℝ):ℝ:=(L^2-a^4/r^2-L^2*a^4/r^4)/(1+wbar L a r)
def aReg(L a r:ℝ):ℝ:=qReg L a r^2/2+a^4/2*(1+L^2/r^2)
def energyReg(L a G r:ℝ):ℝ:=
    (3*aReg L a r-2*a^4*wbar L a r/f a r+L^2*a^4/(2*r^2))/(8*π*G*L)
theorem actual_UV_rationalization {L a r:ℝ}(ap:0<a)(rp:a<r):
    r^2*(wbar L a r-1)=qReg L a r ∧ r^4*(1-wbar L a r+L^2/(2*r^2))=aReg L a r:=by
  have R:=ap.trans rp
  have P:0<1+wbar L a r:=by positivity [wbar_pos (L:=L) ap rp]
  have W2:wbar L a r^2=(1+L^2/r^2)*(1-a^4/r^4):=sq_sqrt (by positivity [fpos ap rp])
  have A:r^2*(wbar L a r-1)=qReg L a r:=by
    unfold qReg
    apply (eq_div_iff P.ne').mpr
    field_simp [R.ne'] at W2 ⊢
    linear_combination W2
  have B:r^4*(1-wbar L a r+L^2/(2*r^2))=(r^2*(wbar L a r-1))^2/2+a^4/2*(1+L^2/r^2):=by
    field_simp [R.ne'] at W2 ⊢
    linear_combination -W2
  exact ⟨A,by rw [B,A];rfl⟩
theorem actual_energyReg {L a G r:ℝ}(lp:0<L)(ap:0<a)(rp:a<r):
    r^4*BYdensity L a G r=energyReg L a G r:=by
  rw [actual_BYdensity lp ap rp,measured_W lp ap rp]
  unfold energyReg
  rw [←(actual_UV_rationalization ap rp (L:=L)).2]
  have R:=ap.trans rp
  have F:=fpos ap rp
  field_simp [lp.ne',R.ne',F.ne']
  unfold f
  field_simp [R.ne'] <;>ring
#print axioms actual_cutoffK
#print axioms intrinsic_curvature
#print axioms actual_energyReg
end AdS5CFT4.Gauge.Eguchi
