import AdS5CFT4.Gauge.KKNonAbelianFiveFormSlice
/-! Match the explicit magnetic dual ansatz, Cvetič–Lü–Pope–
Sadrzadeh–Tran hep-th/0003103v2 §2 eq.(4), T=I, U=−4,
unit angular curvature F_B=g F_A, L=1/g. The source F term
carries the determinant with Y in the last position originally.
Actual row transpositions account for both relative signs and
ordinary wedge factorial coefficients; not an assumed Hodge sign.
-/
noncomputable section
namespace AdS5CFT4.Gauge.KKNonAbelian
open Matrix
open scoped BigOperators

theorem swap12(a b c d e f:Vec):det6 ![a,c,b,d,e,f]= -det6 ![a,b,c,d,e,f]:=by
  have E:(![a,b,c,d,e,f]:I→Vec) ∘ Equiv.swap 1 2=![a,c,b,d,e,f]:=by
    funext i
    fin_cases i <;> norm_num [Function.comp_apply,Equiv.swap_apply_def]
  rw [←E,det6_swap _ _ _ (by decide)]

theorem original_volume_orientation(y a b c d e:Vec):
    det6 ![a,b,c,d,e,y]= -omega5 y a b c d e:=by
  unfold omega5
  rw [swap45 a b c d y e,swap34 a b c y d e,swap23 a b y c d e,swap12 a y b c d e,
    swap01 y a b c d e]
  ring

theorem original_vector_orientation(u v y a b c:Vec):
    det6 ![u,v,a,b,c,y]= -omega3 u v y a b c:=by
  unfold omega3
  rw [swap45 u v a b y c,swap34 u v a y b c,swap23 u v y a b c]
  ring

def eq4Volume(L:ℝ)(y a b c d e:Vec):ℝ:=
    L^4*(-4)*(Nat.factorial 5:ℝ)/(Nat.factorial 5:ℝ)*det6 ![a,b,c,d,e,y]
def eq4Vector(L:ℝ)(F:Mat)(y a b c:Vec):ℝ:=
    -10*L^4*(Nat.factorial 3:ℝ)/(Nat.factorial 5:ℝ)*
      (∑i:I,∑j:I,F i j*det6 ![cartAxis i,cartAxis j,a,b,c,y])

theorem actual_eq4_volume(L:ℝ)(y a b c d e:Vec):
    eq4Volume L y a b c d e=4*L^4*omega5 y a b c d e:=by
  unfold eq4Volume
  rw [original_volume_orientation]
  norm_num [Nat.factorial]
  <;>ring

theorem actual_eq4_vector(L:ℝ)(F:Mat)(hf:skew F)(y a b c:Vec):
    eq4Vector L F y a b c=
      -L^4*(∑i:I,∑j:I,F j i/2*omega3 (cartAxis i) (cartAxis j) y a b c):=by
  unfold eq4Vector
  have H:(∑i:I,∑j:I,F i j*det6 ![cartAxis i,cartAxis j,a,b,c,y])=
      ∑i:I,∑j:I,F j i*omega3 (cartAxis i) (cartAxis j) y a b c:=by
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    rw [original_vector_orientation,hf i j]
    ring
  rw [H]
  have Q:(∑i:I,∑j:I,F j i/2*omega3 (cartAxis i) (cartAxis j) y a b c)=
      (∑i:I,∑j:I,F j i*omega3 (cartAxis i) (cartAxis j) y a b c)/2:=by
    simp_rw [Finset.sum_div]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    ring
  rw [Q]
  norm_num [Nat.factorial]
  ring

/-- This proves the weighted actual Eq.(4) magnetic Bianchi
slice in the physical radius convention. Remaining independent
components, G₅ closure, self-duality and ten-dimensional
Einstein source cancellation are not assumed. -/
theorem actual_eq4_Bianchi_slice {B:Base→Conn}{D:X→Conn}{x:Base}(j:xJet B D x)
    (L:ℝ)(y a b c d:Vec)(μ ν:X)(K:I→I→Vec)(hk:K 0 1=liftedBracket B x y μ ν)
    (hy:unit y)(ha:tangent y a)(hb:tangent y b)(hc:tangent y c)(hd:tangent y d)
    (hs:∀μ,skew (B x μ))(hsd:∀μ ν,skew (D μ ν)):
    L^4*(4*exteriorBracket y ![0,0,a,b,c,d] K-
      (∑i:I,∑j:I,curvature (B x) D μ ν j i/2*dOmega3 (cartAxis i) (cartAxis j) y a b c d))=0:=by
  rw [actual_magnetic_Bianchi_slice j y a b c d μ ν K hk hy ha hb hc hd hs hsd,mul_zero]
#print axioms actual_eq4_volume
#print axioms actual_eq4_vector
#print axioms actual_eq4_Bianchi_slice
end AdS5CFT4.Gauge.KKNonAbelian
