import AdS5CFT4.Gauge.KKNonAbelianPfaffianDet
/-! Exact all-generator contraction of the magnetic F∧ω3
horizontal exterior derivative. Pair sums are over all ordered
real SO(6) matrix indices, with explicit 1/2 antisymmetric
weights. The unit-Y dependence cancels into the genuine
six-dimensional epsilon/Pfaffian determinant.
-/
noncomputable section
namespace AdS5CFT4.Gauge.KKNonAbelian
open Matrix
open scoped BigOperators

abbrev Pair:=I×I
def pairWeight(A:Mat)(p:Pair):ℝ:=A p.2 p.1/2
def pairGenerator(p:Pair)(y:Vec):Vec:=generator (cartAxis p.1) (cartAxis p.2) y
def pairOmega(p:Pair)(y z a b:Vec):ℝ:=omega3 (cartAxis p.1) (cartAxis p.2) y z a b

def omegaF(A:Mat)(y z a b:Vec):ℝ:=∑p:Pair,pairWeight A p*pairOmega p y z a b
def pfaffianMixed(A B:Mat)(a b:Vec):ℝ:=∑p:Pair,∑q:Pair,pairWeight A p*pairWeight B q*
    det6 ![cartAxis p.1,cartAxis p.2,cartAxis q.1,cartAxis q.2,a,b]

theorem actual_pair_generator_resolution(A:Mat)(hA:skew A)(y:Vec):
    (∑p:Pair,pairWeight A p•pairGenerator p y)=action A y:=by
  rw [Fintype.sum_prod_type]
  exact actual_skew_generator_resolution A hA y

def omega3Linear(p:Pair)(y a b:Vec):Vec→ₗ[ℝ] ℝ where
  toFun z:=pairOmega p y z a b
  map_add' u v:=det_fourth_add (cartAxis p.1) (cartAxis p.2) y u v a b
  map_smul' s u:=det_fourth_smul (cartAxis p.1) (cartAxis p.2) y u a b s

theorem actual_omegaF_pair_sum(B:Mat)(hB:skew B)(p:Pair)(y a b:Vec):
    (∑q:Pair,pairWeight B q*pairOmega p y (pairGenerator q y) a b)=
      pairOmega p y (action B y) a b:=by
  have J:=congrArg (omega3Linear p y a b) (actual_pair_generator_resolution B hB y)
  simp only [map_sum,map_smul,smul_eq_mul] at J
  exact J

theorem actual_pfaffian_mixed(A B:Mat)(hA:skew A)(hB:skew B)(y a b:Vec)(hy:unit y)
    (ha:tangent y a)(hb:tangent y b):
    pfaffianMixed A B a b=omegaF A y (action B y) a b+omegaF B y (action A y) a b:=by
  unfold pfaffianMixed
  have E (p q:Pair):det6 ![cartAxis p.1,cartAxis p.2,cartAxis q.1,cartAxis q.2,a,b]=
      pairOmega p y (pairGenerator q y) a b+pairOmega q y (pairGenerator p y) a b:=
    actual_pfaffian_det_split y _ _ _ _ a b hy ha hb
  simp_rw [E,mul_add,Finset.sum_add_distrib]
  have P:(∑p:Pair,∑q:Pair,pairWeight A p*pairWeight B q*pairOmega p y (pairGenerator q y) a b)=
      omegaF A y (action B y) a b:=by
    unfold omegaF
    apply Finset.sum_congr rfl
    intro p _
    calc _=pairWeight A p*(∑q:Pair,pairWeight B q*pairOmega p y (pairGenerator q y) a b):=by
           rw [Finset.mul_sum]
           apply Finset.sum_congr rfl
           intro q _
           ring
         _=_:=by rw [actual_omegaF_pair_sum B hB p]
  have Q:(∑p:Pair,∑q:Pair,pairWeight A p*pairWeight B q*pairOmega q y (pairGenerator p y) a b)=
      omegaF B y (action A y) a b:=by
    rw [Finset.sum_comm]
    unfold omegaF
    apply Finset.sum_congr rfl
    intro q _
    calc _=pairWeight B q*(∑p:Pair,pairWeight A p*pairOmega q y (pairGenerator p y) a b):=by
           rw [Finset.mul_sum]
           apply Finset.sum_congr rfl
           intro p _
           ring
         _=_:=by rw [actual_omegaF_pair_sum A hA q]
  rw [P,Q]
#print axioms actual_pair_generator_resolution
#print axioms actual_pfaffian_mixed
end AdS5CFT4.Gauge.KKNonAbelian
