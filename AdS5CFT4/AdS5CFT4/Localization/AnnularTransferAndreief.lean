import AdS5CFT4.Localization.AnnularHermiteMoments
import AdS5CFT4.Localization.ChiralSlater
import AdS5CFT4.Localization.SphereBridgePairWick

/-! # Exact two-time Slater transfer in a coupled real Gaussian chart
The left and right coordinates are correlated by the original scalar OU
pair. Integrate both actual determinants with the same independent pair
at each row; the result is a genuine mixed Andréief determinant. This
is a Cartan transfer construction; equality to the full Hermitian
two-matrix joint eigenvalue law is a separate physical/math bridge. -/
open Real MeasureTheory Finset Matrix Polynomial
noncomputable section
namespace AdS5CFT4.Localization.AnnularTransfer
open ChiralSlater WilsonMultiplicative JointHermite Annular
open SphereGaussianPair (P μ)
open scoped BigOperators Matrix

def measure(N:ℕ):Measure (Fin N→P):=Measure.pi (fun _=>μ)
def left {N:ℕ}(z:Fin N→P):cartan N:=fun i=>(z i).1
def right {N:ℕ}(r c:ℝ)(z:Fin N→P):cartan N:=fun i=>r*(z i).1+c*(z i).2
def gram {N:ℕ}(f g:Orbitals N)(r c:ℝ):Matrix (Fin N) (Fin N) ℝ:=
  fun i j=>∫z:P,f i z.1*g j (r*z.1+c*z.2) ∂μ

def atom {N:ℕ}(f g:Orbitals N)(r c:ℝ)(p q:Equiv.Perm (Fin N))(z:Fin N→P):ℝ:=
  eps p*eps q*∏i,(f (q i) (z i).1*g (p i) (r*(z i).1+c*(z i).2))

theorem product_expand {N:ℕ}(f g:Orbitals N)(r c:ℝ)(z:Fin N→P):
    S f (left z)*S g (right r c z)=∑p:Equiv.Perm (Fin N),∑q:Equiv.Perm (Fin N),atom f g r c p q z:=by
  rw [ChiralSlater.expansion,ChiralSlater.expansion,mul_comm,sum_mul]
  apply sum_congr rfl;intro p _;rw [mul_sum]
  apply sum_congr rfl;intro q _
  simp only [atom,left,right,prod_mul_distrib];ring

theorem atom_i {N:ℕ}(f g:Orbitals N)(r c:ℝ)
    (I:∀i j,Integrable (fun z:P=>f i z.1*g j (r*z.1+c*z.2)) μ)
    (p q:Equiv.Perm (Fin N)):
    Integrable (atom f g r c p q) (measure N):=
  (Integrable.fintype_prod (f:=fun i:Fin N=>fun z:P=>f (q i) z.1*g (p i) (r*z.1+c*z.2))
    (fun _=>I _ _)).const_mul _

theorem product_i {N:ℕ}(f g:Orbitals N)(r c:ℝ)
    (I:∀i j,Integrable (fun z:P=>f i z.1*g j (r*z.1+c*z.2)) μ):
    Integrable (fun z=>S f (left z)*S g (right r c z)) (measure N):=by
  simp_rw [product_expand]
  exact integrable_finsetSum _ (fun p _=>integrable_finsetSum _ (fun q _=>atom_i f g r c I p q))

theorem mixed_contract {N:ℕ}(f g:Orbitals N)(r c:ℝ)
    (I:∀i j,Integrable (fun z:P=>f i z.1*g j (r*z.1+c*z.2)) μ):
    (∫z,S f (left z)*S g (right r c z) ∂measure N)=(N.factorial:ℝ)*(gram f g r c).det:=by
  have hH(p q:Equiv.Perm (Fin N)):(∫z,atom f g r c p q z ∂measure N)=
      eps p*eps q*∏i,gram f g r c (q i) (p i):=by
    unfold atom gram measure
    rw [integral_const_mul]
    apply congrArg (fun v:ℝ=>eps p*eps q*v)
    exact integral_fin_nat_prod_eq_prod (μ:=fun _:Fin N=>μ) (fun i z=>f (q i) z.1*g (p i) (r*z.1+c*z.2))
  have row(p:Equiv.Perm (Fin N)):(∑q,eps p*eps q*∏i,gram f g r c (q i) (p i))=(gram f g r c).det:=by
    calc
      _=eps p*((gram f g r c).submatrix id p).det := by
        rw [Matrix.det_apply',Finset.mul_sum];apply sum_congr rfl;intro q _;simp [mul_assoc]
      _=_ := by
        rw [Matrix.det_permute'];change eps p*(eps p*(gram f g r c).det)=_
        rw [←mul_assoc,show eps p*eps p=1 from by exact_mod_cast Int.isUnit_mul_self p.sign.isUnit,one_mul]
  simp_rw [product_expand,integral_finsetSum _ (fun p _=>integrable_finsetSum _ (fun q _=>atom_i f g r c I p q)),
    integral_finsetSum _ (fun q _=>atom_i f g r c I _ q),hH,row]
  simp [Fintype.card_perm]

def basis {N:ℕ}(a:Fin N→ℕ):Orbitals N:=fun i=>JointHermite.orbital (a i)
def wave {N:ℕ}(a:Fin N→ℕ)(x:cartan N):ℝ:=S (basis a) x

theorem normalized_i(i j:ℕ)(r c:ℝ):
    Integrable (fun z:P=>JointHermite.orbital i z.1*JointHermite.orbital j (r*z.1+c*z.2)) μ:=by
  have H:= (SphereBridge.shifted_poly_i (hermiteR i) (hermiteR j) r c).div_const
    (sqrt (i.factorial:ℝ)*sqrt (j.factorial:ℝ))
  apply H.congr
  filter_upwards with z
  simp only [JointHermite.orbital,hfun,div_mul_div_comm]

theorem normalized_pair(i j:ℕ)(r c:ℝ)(HR:r^2+c^2=1):
    (∫z:P,JointHermite.orbital i z.1*JointHermite.orbital j (r*z.1+c*z.2) ∂μ)=if i=j then r^j else 0:=by
  unfold JointHermite.orbital hfun
  simp_rw [div_mul_div_comm]
  rw [integral_div]
  change (∫z:P,SphereBridge.h i z.1*SphereBridge.h j (r*z.1+c*z.2) ∂μ)/_=_
  rw [SphereBridge.hermite_pair_read i j r c HR]
  by_cases E:i=j
  · subst j;rw [if_pos rfl,if_pos rfl,←sq,sq_sqrt (by positivity)]
    field_simp
  · rw [if_neg E,zero_div,if_neg E]

theorem basis_i {N:ℕ}(a b:Fin N→ℕ)(r c:ℝ):
    Integrable (fun z=>wave a (left z)*wave b (right r c z)) (measure N):=
  product_i _ _ _ _ (fun i j=>normalized_i (a i) (b j) r c)

theorem basis_contract {N:ℕ}(a b:Fin N→ℕ)(r c:ℝ)(HR:r^2+c^2=1):
    (∫z,wave a (left z)*wave b (right r c z) ∂measure N)=
      (N.factorial:ℝ)*(Matrix.of (fun i j:Fin N=>if a i=b j then r^(b j) else 0)).det:=by
  unfold wave
  rw [mixed_contract (basis a) (basis b) r c (fun i j=>normalized_i (a i) (b j) r c)]
  congr 2
  ext i j
  exact normalized_pair _ _ _ _ HR

#print axioms mixed_contract
#print axioms basis_contract
end AdS5CFT4.Localization.AnnularTransfer
