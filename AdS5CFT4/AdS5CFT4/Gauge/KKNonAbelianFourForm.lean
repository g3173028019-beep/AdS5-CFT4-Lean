import AdS5CFT4.Gauge.KKNonAbelianPfaffianMatrix
/-! Selected actual four-horizontal/two-vertical Bianchi component
of the round T=I IIB five-form Ansatz. Cvetič et al.
hep-th/0003103v2 eqs.(3),(4),(7), physical B=gA, L=1/g.
The actual horizontal bracket determines d(angular ω3);
the six signed F∧dω3 terms are retained. The electric
D(*F) contraction uses the previously derived actual index
transport. Unit-Y dependence cancels, giving the original
epsilon-CS Yang–Mills coefficient. No Einstein or scalar
consistent-truncation theorem inferred from this slice.
-/
noncomputable section
namespace AdS5CFT4.Gauge.KKNonAbelian
open Matrix
open scoped BigOperators

def exteriorThreeBracket(u v y:Vec)(w:Fin 4→Vec)(K:Fin 4→Fin 4→Vec):ℝ:=
    -omega3 u v y (K 0 1) (w 2) (w 3)+omega3 u v y (K 0 2) (w 1) (w 3)-
    omega3 u v y (K 0 3) (w 1) (w 2)-omega3 u v y (K 1 2) (w 0) (w 3)+
    omega3 u v y (K 1 3) (w 0) (w 2)-omega3 u v y (K 2 3) (w 0) (w 1)

theorem omega3_second_zero(u v y h a:Vec):omega3 u v y h 0 a=0:=by
  unfold omega3
  apply det6_zero_row _ (4:I)
  simp
theorem actual_three_HH(u v y a b:Vec)(K:Fin 4→Fin 4→Vec):
    exteriorThreeBracket u v y ![0,0,a,b] K= -omega3 u v y (K 0 1) a b:=by
  unfold exteriorThreeBracket
  simp [omega3_second_zero]
theorem actual_HH_angular_three {B:Base→Conn}{D:X→Conn}{x:Base}(j:xJet B D x)
    (u v y a b:Vec)(μ ν:X)(K:Fin 4→Fin 4→Vec)(hk:K 0 1=liftedBracket B x y μ ν):
    exteriorThreeBracket u v y ![0,0,a,b] K=
      omega3 u v y (action (curvature (B x) D μ ν) y) a b:=by
  rw [actual_three_HH,hk]
  have E:liftedBracket B x y μ ν= -action (curvature (B x) D μ ν) y:=by
    funext i
    exact actual_nonabelian_bracket j y μ ν i
  rw [E]
  unfold omega3
  rw [←neg_one_smul ℝ (action (curvature (B x) D μ ν) y),det_fourth_smul]
  ring

def magneticPair(A B:Mat)(y a b:Vec):ℝ:=
    omegaF A y (action B y) a b+omegaF B y (action A y) a b

def magnetic4(L:ℝ)(F:X→X→Mat)(μ ν ρ σ:X)(y a b:Vec):ℝ:=
    -L^4*(magneticPair (F μ ν) (F ρ σ) y a b-
      magneticPair (F μ ρ) (F ν σ) y a b+
      magneticPair (F μ σ) (F ν ρ) y a b)
def CS4(F:X→X→Mat)(μ ν ρ σ:X):Mat:=
    pfMatrix (F μ ν) (F ρ σ)-pfMatrix (F μ ρ) (F ν σ)+pfMatrix (F μ σ) (F ν ρ)

theorem actual_magnetic_four_projection(L:ℝ)(F:X→X→Mat)(hf:∀μ ν,skew (F μ ν))
    (μ ν ρ σ:X)(y a b:Vec)(hy:unit y)(ha:tangent y a)(hb:tangent y b):
    magnetic4 L F μ ν ρ σ y a b= -L^4*matPair (CS4 F μ ν ρ σ) a b:=by
  have M (A B:Mat)(hA:skew A)(hB:skew B):magneticPair A B y a b=matPair (pfMatrix A B) a b:=by
    unfold magneticPair
    rw [←actual_pfaffian_mixed A B hA hB y a b hy ha hb,actual_pf_matrix_pair]
  unfold magnetic4 CS4
  rw [M _ _ (hf μ ν) (hf ρ σ),M _ _ (hf μ ρ) (hf ν σ),M _ _ (hf μ σ) (hf ν ρ)]
  rw [matPair_add,matPair_sub]
#print axioms actual_HH_angular_three
#print axioms actual_magnetic_four_projection
end AdS5CFT4.Gauge.KKNonAbelian
