import AdS5CFT4.Gauge.MagneticProduct

/-! # Unique magnetic product solution of the original E–M equations
The canonical equal-Cartan connection is A, while the boundary source is
A_R=A/L, hence B_bulk=L B_R. The product exists only if B≠0. This
classification concerns constant transverse size and says nothing by
itself about the interpolating asymptotically AdS₅ magnetic brane. -/
noncomputable section
namespace AdS5CFT4.Gauge.MagneticBTZ
open Matrix Real
open scoped BigOperators
def ecc (L ℓ H W r B:ℝ):Prop:=∀i j:I,
  ric5 ℓ H W r i j=(-4/L^2)*met ℓ H W r i j+source5 ℓ H W r B i j
def longitudinal (L:ℝ):=L/sqrt 3
def transverse (L B:ℝ):=L*|B|/(2*sqrt 3)
def gauge (B x:ℝ):I→ℝ | .inr j=>if j=1 then B*x else 0 | _=>0
def dxPlane (a:I) (f:ℝ→ℝ) (x:ℝ):=if a=.inr 0 then deriv f x else 0
theorem actual_field (B x:ℝ) (i j:I):dxPlane i (fun t=>gauge B t j) x-dxPlane j (fun t=>gauge B t i) x=magnetic B i j:=by
  have d:deriv (fun t:ℝ=>B*t) x=B:=by simpa using ((hasDerivAt_id' x).const_mul B).deriv
  rcases i with i|i <;>rcases j with j|j
  · simp [gauge,magnetic,dxPlane]
  · fin_cases j <;>simp [gauge,magnetic,dxPlane]
  · fin_cases i <;>simp [gauge,magnetic,dxPlane]
  · fin_cases i <;>fin_cases j <;>norm_num [gauge,magnetic,dxPlane,d]

def gaugeDiv (ℓ H W B:ℝ) (r:ℝ) (n:I):=∑i:I,dx5 i (fun t=>(t/ℓ)*W*raiseF ℓ H W t B i n) r
theorem maxwell_all (ℓ H W B r:ℝ) (n:I):gaugeDiv ℓ H W B r n=0:=by
  unfold gaugeDiv;simp_rw [raised_magnetic]
  cases n <;>simp [Fintype.sum_sum_type,dx5,magnetic,dx]
theorem cs_zero (B:ℝ) (i j k l:I):
    magnetic B i j*magnetic B k l-magnetic B i k*magnetic B j l+magnetic B i l*magnetic B j k=0:=by
  cases i with
  | inl i=>simp [magnetic]
  | inr i=>cases j <;>cases k <;>cases l <;>simp [magnetic]
           rename_i j k l;fin_cases i <;>fin_cases j <;>fin_cases k <;>fin_cases l <;>norm_num

theorem balance {L ℓ H W r B:ℝ} (hℓ:0<ℓ) (hW:0<W) (hr:0<r):
    ecc L ℓ H W r B ↔ (-2/ℓ^2= -4/L^2-(B/W)^2/6 ∧ 0= -4/L^2+(B/W)^2/3):=by
  constructor
  · intro e
    have a:=e (.inl 0) (.inl 1);have q:=e (.inr 0) (.inr 0)
    rw [ricci_product,sourced] at a q
    simp [extR,met,matter,g,chart,AdS5CFT4.Moduli.Black.metric,ricci3 hℓ hr] at a q
    exact ⟨by linarith,by rcases mul_eq_zero.mp (by linear_combination (norm:=ring_nf) -q : (-4/L^2+(B/W)^2/3)*W=0) with h|h;exact h.symm;exact (hW.ne' h).elim⟩
  · rintro ⟨a,b⟩ i j
    rw [ricci_product,sourced]
    rcases i with i|i <;>rcases j with j|j
    · simp only [extR,met,matter,ricci3 hℓ hr];rw [a];ring
    · simp [extR,met,matter]
    · simp [extR,met,matter]
    · simp only [extR,met,matter];linear_combination (if i=j then W else 0)*b

theorem classified {L ℓ H W r B:ℝ} (hL:0<L) (hℓ:0<ℓ) (hW:0<W) (hr:0<r):
    ecc L ℓ H W r B ↔ ℓ=longitudinal L ∧ W=transverse L B:=by
  rw [balance hℓ hW hr]
  have rt:0<sqrt (3:ℝ):=by positivity
  have sq:(sqrt (3:ℝ))^2=3:=Real.sq_sqrt (by norm_num)
  constructor
  · rintro ⟨a,b⟩
    have e1:(B/W)^2=12/L^2:=by linear_combination -3*b
    have e2:2/ℓ^2=6/L^2:=by linear_combination -a-b/2
    have q1:L^2*B^2=12*W^2:=by rw [div_pow] at e1;field_simp [hL.ne',hW.ne'] at e1;linear_combination (norm:=ring_nf) e1
    have q2:L^2=3*ℓ^2:=by field_simp [hL.ne',hℓ.ne'] at e2;linarith
    unfold longitudinal transverse
    constructor
    · rw [eq_div_iff rt.ne'];nlinarith [sq_nonneg (ℓ*sqrt 3-L),mul_nonneg (le_of_lt hℓ) rt.le,
        show (ℓ*sqrt 3)^2=L^2 by rw [mul_pow,sq,q2];ring]
    · rw [eq_div_iff (by positivity)];have ee:(W*(2*sqrt 3))^2=(L*|B|)^2:=by rw [mul_pow,mul_pow,mul_pow,sq,sq_abs,q1];ring
      nlinarith [mul_nonneg hL.le (abs_nonneg B),mul_nonneg hW.le (by positivity : 0≤2*sqrt (3:ℝ))]
  · rintro ⟨rfl,rfl⟩
    have n:B≠0:=by intro e;simp [transverse,e] at hW
    have absB:|B|≠0:=abs_ne_zero.mpr n
    unfold longitudinal transverse
    constructor <;> field_simp [hL.ne',rt.ne',absB] <;> rw [sq_abs] <;> nlinarith
#print axioms actual_field
#print axioms maxwell_all
#print axioms classified
end AdS5CFT4.Gauge.MagneticBTZ
