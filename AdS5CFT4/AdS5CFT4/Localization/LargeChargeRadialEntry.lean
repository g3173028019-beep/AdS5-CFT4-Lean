import AdS5CFT4.Localization.MassRadialLaguerreMoments
/-! # The exact fixed-color radial heavy-state Jacobi matrix
Rescale the *monic* Laguerre basis by r^j rather than using square
roots of norms. The multiplication operator r X has entries
1, r(a+2j), r² j(a+j−1). The genuine measured diagonal entries are
the actual normalized radial-state moments, and cross entries
are measured off-diagonal matrix elements with the target norm.
-/
noncomputable section
open Real Polynomial
namespace AdS5CFT4.Localization.LargeChargeRadial
open TTStarRadialMeasure TTStarRadialPolynomial TTStarLaguerreTower TTStarHankel MassLocal
def basis(a r:ℝ)(j:ℕ):ℝ[X]:=C (r^j)*P a j
def op(r:ℝ):ℝ[X]:=C r*X
def stay(a r:ℝ)(j:ℕ):ℝ:=r*(a+2*j)
def down(a r:ℝ)(j:ℕ):ℝ:=r^2*j*(a+j-1)
lemma basis_raise(a r:ℝ)(j:ℕ):
    op r*basis a r (j+1)=basis a r (j+2)+
      C (stay a r (j+1))*basis a r (j+1)+C (down a r (j+1))*basis a r j:=by
  unfold op basis stay down
  have E:(C r*X)*(C (r^(j+1))*P a (j+1))=C (r^(j+2))*(X*P a (j+1)):=by
    simp only [pow_succ,map_mul]
    ring
  rw [E,laguerre_three]
  push_cast
  simp only [pow_succ,pow_two,map_add,map_mul,map_sub,map_one,map_ofNat]
  ring <;> simp

def norm{N:ℕ}(N2:1<N)(r:ℝ)(j:ℕ):ℝ:=Rread N2 ((basis (shape N) r j)^2)
lemma norm_value{N:ℕ}(N2:1<N)(r:ℝ)(j:ℕ):
    norm N2 r j=r^(2*j)*h (shape N) j:=by
  rw [norm,basis,mul_pow,←map_pow,radial_read_C,radial_read_sq]
  rw [mul_comm 2 j,pow_mul]
lemma hpos{N:ℕ}(N2:1<N)(j:ℕ):0<h (shape N) j:=by
  unfold h
  positivity [rising_positive (shape_positive N2) j]
lemma norm_pos{N:ℕ}(N2:1<N){r:ℝ}(R:0<r)(j:ℕ):0<norm N2 r j:=by
  rw [norm_value];exact mul_pos (pow_pos R _) (hpos N2 j)

def entry{N:ℕ}(N2:1<N)(r:ℝ)(p i j:ℕ):ℝ:=
  Rread N2 (op r^p*basis (shape N) r i*basis (shape N) r j)/norm N2 r j
lemma entry_zero{N:ℕ}(N2:1<N){r:ℝ}(R:0<r)(i j:ℕ):
    entry N2 r 0 i j=if i=j then 1 else 0:=by
  unfold entry
  rw [pow_zero,one_mul]
  by_cases D:i=j
  · subst j;rw [←pow_two,←norm,div_self (norm_pos N2 R i).ne']
    simp
  · rw [if_neg D,basis,basis,show (C (r^i)*P (shape N) i)*(C (r^j)*P (shape N) j)
       =C (r^i*r^j)*(P (shape N) i*P (shape N) j) by rw [map_mul];ring,
       radial_read_C,radial_read_cross N2 D,mul_zero,zero_div]
lemma entry_step{N:ℕ}(N2:1<N)(r:ℝ)(p i j:ℕ):
    entry N2 r (p+1) (i+1) j=entry N2 r p (i+2) j+
      stay (shape N) r (i+1)*entry N2 r p (i+1) j+
      down (shape N) r (i+1)*entry N2 r p i j:=by
  unfold entry
  rw [pow_succ,mul_assoc (op r^p),basis_raise]
  simp only [mul_add,add_mul,map_add,add_div]
  have H(c:ℝ)(z:ℝ[X]):Rread N2 (op r^p*(C c*z)*basis (shape N) r j)/norm N2 r j=
      c*(Rread N2 (op r^p*z*basis (shape N) r j)/norm N2 r j):=by
    rw [show op r^p*(C c*z)*basis (shape N) r j=C c*(op r^p*z*basis (shape N) r j) by ring,
       radial_read_C,mul_div_assoc]
  rw [H,H]
/-- This is the genuine normalized diagonal moment of the original radial
state, not a separately defined walk statistic. -/
theorem measured_diagonal{N:ℕ}(N2:1<N){r:ℝ}(R:0<r)(p j:ℕ):
    entry N2 r p j j=
      Rread N2 ((C r*X)^p*(Lp N j)^2)/h (shape N) j:=by
  rw [entry,norm_value]
  unfold basis op
  have H:((C r*X)^p*(C (r^j)*P (shape N) j))*(C (r^j)*P (shape N) j)=
      C (r^(2*j))*((C r*X)^p*(P (shape N) j)^2):=by
    rw [mul_comm 2 j,pow_mul,pow_two,map_mul]
    ring
  rw [H,radial_read_C]
  exact mul_div_mul_left _ _ (pow_pos R _).ne'
#print axioms entry_step
#print axioms measured_diagonal
end AdS5CFT4.Localization.LargeChargeRadial
