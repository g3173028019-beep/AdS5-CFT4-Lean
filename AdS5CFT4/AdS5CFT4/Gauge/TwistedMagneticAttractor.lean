import AdS5CFT4.Gauge.TwistedMagneticMaxwell
/-! Equal three-Cartan magnetic STU attractor. Fixed scalar X_i=1;
F_i=L a dω with a=1/3. The original trace-reversed E–M equations
uniquely fix the two radii among positive solutions. 5d STU action
and its fixed-point BPS variations (Benini–Bobev 1302.4451v2 (3.20))
are specified physical inputs, not a new proof of the full IIB
consistent truncation. -/
noncomputable section
namespace AdS5CFT4.Gauge.TwistedMagnetic
open Matrix Real
open scoped BigOperators
def twist : Three:=fun _=>1/3
def ell (L:ℝ):ℝ:=2*L/3
def areaScale (L:ℝ):ℝ:=L^2/3
def Einstein (L l H W r y:ℝ)(a:Three):Prop :=
    ∀i j:I,Ric l H W r y i j= -4/L^2*met l H W r y i j+
      ∑p:Fin 3,stress l H W r y L (a p) i j

theorem balance {L l W r y:ℝ}(hl:0<l)(hw:0<W)(hr:0<r)(hy:0<y)(H:ℝ):
    Einstein L l H W r y twist ↔
      (-2/l^2= -4/L^2-(L/W)^2/18 ∧ -1/W= -4/L^2+(L/W)^2/9):=by
  unfold Einstein
  simp_rw [actual_ricci hl hw hr hy,actual_stress hw hy]
  constructor
  · intro E
    have a:=E (.inl 0) (.inl 1)
    have b:=E (.inr 0) (.inr 0)
    simp [met,factorRic,matter,twist,Fin.sum_univ_three,MagneticBTZ.g,MagneticBTZ.chart,
      AdS5CFT4.Moduli.Black.metric] at a
    simp [met,factorRic,matter,twist,Fin.sum_univ_three,hg] at b
    constructor
    · linear_combination (norm:=ring_nf) a
    · have B:(-1/W+4/L^2-(L/W)^2/9)*(W/y^2)=0:=by
        linear_combination (norm:=ring_nf) b
      rcases mul_eq_zero.mp B with H|H
      · linear_combination (norm:=ring_nf) H
      · exact (div_ne_zero hw.ne' (pow_ne_zero _ hy.ne') H).elim
  · rintro ⟨a,b⟩ i j
    rcases i with i|i <;>rcases j with j|j
    · simp [met,factorRic,matter,twist,Fin.sum_univ_three]
      rw [a];ring
    · simp [met,factorRic,matter,twist]
    · simp [met,factorRic,matter,twist]
    · simp [met,factorRic,matter,twist,Fin.sum_univ_three]
      rw [b];ring

theorem classified {L l W r y:ℝ}(hL:0<L)(hl:0<l)(hw:0<W)(hr:0<r)(hy:0<y)(H:ℝ):
    Einstein L l H W r y twist ↔ l=ell L ∧ W=areaScale L:=by
  rw [balance hl hw hr hy]
  constructor
  · rintro ⟨A,B⟩
    have E:36*W^2-9*L^2*W-L^4=0:=by
      field_simp [hL.ne',hw.ne'] at B
      linear_combination (norm:=ring_nf) B
    have Q:(3*W-L^2)*(12*W+L^2)=0:=by linear_combination E
    have w: W=L^2/3:=by
      rcases mul_eq_zero.mp Q with a|b
      · linarith [a]
      · nlinarith
    rw [w] at A
    have eq:l^2=4*L^2/9:=by
      field_simp [hl.ne',hL.ne'] at A
      nlinarith [A]
    unfold ell areaScale
    exact ⟨by nlinarith [sq_nonneg (l-2*L/3)],w⟩
  · rintro ⟨rfl,rfl⟩
    unfold ell areaScale
    constructor <;>field_simp [hL.ne'] <;>ring

/-- Original STU magnetic scalar source projected onto log X tangent
sum δ log X_i=0. At X=1 the kinetic potential derivative equals
the constant term in every Cartan. Equal fields leave no trace-free
scalar force; no scalar equation is suppressed by hand. -/
def force (L l H W r y:ℝ)(a:Three)(p:Fin 3):ℝ:=
    4/L^2-fSq l H W r y L (a p)/2
def projected (L l H W r y:ℝ)(a:Three)(p:Fin 3):ℝ:=
    force L l H W r y a p-(∑q:Fin 3,force L l H W r y a q)/3
theorem zero_scalar_source (L l H W r y:ℝ)(p:Fin 3):
    projected L l H W r y twist p=0:=by
  unfold projected force twist
  rw [Fin.sum_univ_three];ring

theorem actual_fixed_point {L r y:ℝ}(hL:0<L)(hr:0<r)(hy:0<y):
    Einstein L (ell L) 0 (areaScale L) r y twist ∧
    (∀p:Fin 3,∀j:I,maxwell (ell L) 0 (areaScale L) r y L (twist p) j=0) ∧
    (∀p:Fin 3,projected L (ell L) 0 (areaScale L) r y twist p=0) ∧
    (∀p q:Fin 3,∀i j k l:I,F L (twist p) y i j*F L (twist q) y k l-
      F L (twist p) y i k*F L (twist q) y j l+F L (twist p) y i l*F L (twist q) y j k=0):=by
  have hl:0<ell L:=by unfold ell;positivity
  have hw:0<areaScale L:=by unfold areaScale;positivity
  exact ⟨(classified hL hl hw hr hy 0).mpr ⟨rfl,rfl⟩,
    fun p j=>maxwell_actual hw hy _ _ _ _ _ j,
    zero_scalar_source _ _ _ _ _ _,
    fun p q i j k l=>CS_zero _ _ _ _ _ _ _ _⟩
#print axioms balance
#print axioms classified
#print axioms actual_fixed_point
end AdS5CFT4.Gauge.TwistedMagnetic
