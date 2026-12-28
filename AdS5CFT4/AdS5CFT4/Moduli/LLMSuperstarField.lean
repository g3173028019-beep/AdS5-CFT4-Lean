import AdS5CFT4.Moduli.LLMDiskConvolution
/-! One-charge m=0 superstar in AdS-radius units L=1. The
uniform gray disk is the *actual* linear superposition of
the checked black LLM disk kernels with filling ν=1/(1+q),
radius √(1+q). The field and its angular shift are computed
in the real polar chart before reading off the metric.
Literature comparison: Gubser–Heckman hep-th/0411001 §6. -/
noncomputable section
namespace AdS5CFT4.Moduli.LLM.Superstar
open Real Set Filter MeasureTheory Metric
open scoped Topology

def fill(q:ℝ):ℝ:=1/(1+q)
def rad(q:ℝ):ℝ:=sqrt (1+q)
def greyZ(q ρ y:ℝ):ℝ:=1/2-fill q*(1/2-diskZ (rad q) ρ y)
def greyV(q ρ y:ℝ):ℝ:=fill q*diskV (rad q) ρ y
def scalarIntegral(q ρ y:ℝ):ℝ:=
  1/2-∫w in ball (0:ℂ) (rad q),fill q*K y ((ρ:ℂ)-w)
def connectionIntegral(q ρ y:ℝ):ℝ:=
  ∫w in ball (0:ℂ) (rad q),fill q*(ρ*VY (ρ-w.re) (-w.im) y)

theorem actual_grey_fields(q:ℝ){ρ y:ℝ}(P:0≤ρ)(Y:0<y):
    scalarIntegral q ρ y=greyZ q ρ y ∧ connectionIntegral q ρ y=greyV q ρ y:=by
  obtain ⟨S,V⟩:=disk_convolution (sqrt_nonneg _) P Y
  unfold scalarIntegral connectionIntegral greyZ greyV
  rw [integral_const_mul,integral_const_mul]
  rw [zfield,filling_original measurableSet_ball] at S
  change (1/2-∫w in ball (0:ℂ) (rad q),K y ((ρ:ℂ)-w))=diskZ (rad q) ρ y at S
  constructor
  · rw [←S];ring
  · change polarConnection (rad q) ρ y=diskV (rad q) ρ y at V
    rw [←V];rfl

def F(q r:ℝ):ℝ:=1+r^2+q
def T(θ:ℝ):ℝ:=sin θ^2
def CSq(θ:ℝ):ℝ:=cos θ^2
def S(q r θ:ℝ):ℝ:=r^2+(1+q)*T θ
def D(q r θ:ℝ):ℝ:=1+q*T θ/r^2
def W(q r θ:ℝ):ℝ:=sqrt (D q r θ)
def planeR(q r θ:ℝ):ℝ:=sqrt (F q r)*cos θ
def yCoord(r θ:ℝ):ℝ:=r*sin θ

theorem Fpos{q:ℝ}(Q:0≤q)(r:ℝ):0<F q r:=by unfold F;positivity
theorem Spos{q r:ℝ}(Q:0≤q)(P:0<r)(θ:ℝ):0<S q r θ:=by unfold S T;positivity
theorem Dpos{q r:ℝ}(Q:0≤q)(P:0<r)(θ:ℝ):0<D q r θ:=by unfold D T;positivity
theorem Wpos{q r:ℝ}(Q:0≤q)(P:0<r)(θ:ℝ):0<W q r θ:=sqrt_pos.mpr (Dpos Q P θ)
theorem Wsq{q r:ℝ}(Q:0≤q)(P:0<r)(θ:ℝ):W q r θ^2=D q r θ:=sq_sqrt (Dpos Q P θ).le
theorem TC(θ:ℝ):T θ+CSq θ=1:=sin_sq_add_cos_sq θ
theorem actual_coordinates {q r θ:ℝ}(Q:0≤q)(P:0<r)(θ0:0<θ)(θ1:θ<Real.pi/2):
    0<yCoord r θ ∧ 0<planeR q r θ:=by
  have s:=sin_pos_of_pos_of_lt_pi θ0 (by linarith [pi_pos])
  have c:=cos_pos_of_mem_Ioo (show θ∈Ioo (-(Real.pi/2)) (Real.pi/2) from ⟨by linarith [pi_pos],θ1⟩)
  unfold yCoord planeR
  exact ⟨mul_pos P s,mul_pos (sqrt_pos.mpr (Fpos Q r)) c⟩

theorem disk_discriminant {q r:ℝ}(Q:0≤q)(P:0<r)(θ:ℝ):
    B (rad q) (planeR q r θ) (yCoord r θ)=r^2-(1+q)*T θ ∧
    disc (rad q) (planeR q r θ) (yCoord r θ)=S q r θ ∧
    A (rad q) (planeR q r θ) (yCoord r θ)=S q r θ+2*(1+q)*CSq θ:=by
  have R2:rad q^2=1+q:=sq_sqrt (by positivity)
  have E:planeR q r θ^2=F q r*CSq θ:=by unfold planeR CSq;rw [mul_pow,sq_sqrt (Fpos Q r).le]
  have Y:yCoord r θ^2=r^2*T θ:=by unfold yCoord T;ring
  have B0:B (rad q) (planeR q r θ) (yCoord r θ)=r^2-(1+q)*T θ:=by
    rw [B,E,Y,R2,show CSq θ=1-T θ by linarith [TC θ]]
    unfold F
    ring
  have A0:A (rad q) (planeR q r θ) (yCoord r θ)=S q r θ+2*(1+q)*CSq θ:=by
    rw [A,E,Y,R2,show CSq θ=1-T θ by linarith [TC θ]]
    unfold F S
    ring
  refine ⟨B0,?_,A0⟩
  unfold disc
  rw [B0,Y,R2,show (r^2-(1+q)*T θ)^2+4*(r^2*T θ)*(1+q)=S q r θ^2 by unfold S;ring]
  exact sqrt_sq (Spos Q P θ).le

theorem gray_factors{q r:ℝ}(Q:0≤q)(P:0<r)(θ:ℝ):
    1-2*greyZ q (planeR q r θ) (yCoord r θ)=2*T θ/S q r θ ∧
    1+2*greyZ q (planeR q r θ) (yCoord r θ)=2*r^2*D q r θ/S q r θ ∧
    greyV q (planeR q r θ) (yCoord r θ)=CSq θ/S q r θ:=by
  obtain ⟨Bb,Dd,Aa⟩:=disk_discriminant Q P θ
  have K:0<1+q:=by positivity
  have Sp:=Spos Q P θ
  unfold greyZ greyV diskZ diskV fill
  rw [Bb,Dd,Aa]
  have ss:S q r θ=r^2+(1+q)*T θ:=rfl
  have dd:r^2*D q r θ=r^2+q*T θ:=by unfold D;field_simp [P.ne'] <;>ring
  refine ⟨?_,?_,?_⟩
  · field_simp [K.ne',Sp.ne'] ;rw [ss];ring
  · rw [show 2*r^2*D q r θ=2*(r^2+q*T θ) by linear_combination 2*dd]
    field_simp [K.ne',Sp.ne'];rw [ss];ring
  · field_simp [K.ne',Sp.ne'];ring

theorem actual_warps{q r θ:ℝ}(Q:0≤q)(P:0<r)(θ0:0<θ)(θ1:θ<Real.pi/2):
    let z:=greyZ q (planeR q r θ) (yCoord r θ)
    hInv (yCoord r θ) z=S q r θ/W q r θ ∧
    spherePlus (yCoord r θ) z=r^2*W q r θ ∧
    sphereMinus (yCoord r θ) z=T θ/W q r θ:=by
  let z:=greyZ q (planeR q r θ) (yCoord r θ)
  have Sp:=Spos Q P θ;have Wp:=Wpos Q P θ
  have ws:=Wsq Q P θ
  have s:=sin_pos_of_pos_of_lt_pi θ0 (by linarith [pi_pos])
  have Yp:0<yCoord r θ:=(actual_coordinates Q P θ0 θ1).1
  obtain ⟨M,A,V⟩:=gray_factors Q P θ
  change 1-2*z=2*T θ/S q r θ at M
  change 1+2*z=2*r^2*D q r θ/S q r θ at A
  have R1:1-4*z^2=(2*yCoord r θ*W q r θ/S q r θ)^2:=by
    rw [show 1-4*z^2=(1-2*z)*(1+2*z) by ring,M,A]
    unfold yCoord T
    rw [div_pow,mul_pow,mul_pow,ws]
    ring
  have R2:(1+2*z)/(1-2*z)=(r*W q r θ/sin θ)^2:=by
    rw [A,M,div_pow,mul_pow,ws]
    unfold T
    field_simp [Sp.ne',s.ne'] <;>ring
  have R3:(1-2*z)/(1+2*z)=(sin θ/(r*W q r θ))^2:=by
    rw [A,M,div_pow,mul_pow,ws]
    unfold T
    field_simp [Sp.ne',P.ne',(Dpos Q P θ).ne'] <;>ring
  dsimp only
  rw [hInv,spherePlus,sphereMinus,R1,R2,R3,sqrt_sq (by positivity),sqrt_sq (by positivity),sqrt_sq (by positivity)]
  unfold T yCoord
  refine ⟨?_,?_,?_⟩
  all_goals field_simp [s.ne',Sp.ne',Wp.ne',P.ne'] <;>ring

#print axioms actual_grey_fields
#print axioms disk_discriminant
#print axioms gray_factors
#print axioms actual_warps
end AdS5CFT4.Moduli.LLM.Superstar
