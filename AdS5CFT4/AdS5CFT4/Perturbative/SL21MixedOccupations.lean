import AdS5CFT4.Perturbative.SU11HarmonicLink

/-! Actual six-constituent SL(2|1) mixed sector with one scalar,
one fermion and one total derivative. The physical central
charge and Pauli exclusion force exactly four occupation patterns;
do not manually expand all exterior products or assume the mixing. -/
noncomputable section
namespace AdS5CFT4.Perturbative.HarmonicCut.SL21
open Complex
open HarmonicCut

def actualWord(p q t s u v:Bool):List Leg:=
  [(p,.a 0),(q,.a 0),(t,.b 0),(s,.c 2),(u,.c 3),(v,.c 3)]

/-- s records the scalar's c₂ location, t the derivative's b location;
the two a locations are the fermion's site !s and derivative's t. -/
def basisWord(s t:Bool):List Leg:=actualWord (!s) t t s false true
def basisState(s t:Bool):Graded:=val (basisWord s t)

theorem basis_physical(s t:Bool):physical (basisWord s t):=by
  cases s <;>cases t <;>norm_num [basisWord,actualWord,physical,siteCharge,charge]

theorem actualWord_a_swap(p q t s u v:Bool):
    val (actualWord p q t s u v)=val (actualWord q p t s u v):=by
  simp only [actualWord,val,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,mul_one]
  exact aa_comm p q _

theorem actualWord_pauli(p q t s u:Bool):
    val (actualWord p q t s u u)=0:=by
  simp only [actualWord,val,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,mul_one]
  change A p*(A q*(create (t,Species.b 0)*(C s 2*(C u 3*C u 3))))=0
  rw [c_sq,mul_zero,mul_zero,mul_zero,mul_zero]

theorem actualWord_c3_swap(p q t s u v:Bool):
    val (actualWord p q t s u v)= -val (actualWord p q t s v u):=by
  simp only [actualWord,val,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,mul_one]
  change A p*(A q*(create (t,Species.b 0)*(C s 2*(C u 3*C v 3))))=
    -(A p*(A q*(create (t,Species.b 0)*(C s 2*(C v 3*C u 3)))))
  rw [c_swap,mul_neg,mul_neg,mul_neg,mul_neg]

theorem force_a_locations(p q t s u v:Bool)(h:u≠v)(P:physical (actualWord p q t s u v)):
    (p= !s ∧ q=t)∨(p=t ∧ q= !s):=by
  cases p <;>cases q <;>cases t <;>cases s <;>cases u <;>cases v <;>
    norm_num [physical,actualWord,siteCharge,charge] at *

theorem normalize_occupied(p q t s u v:Bool)(h:u≠v)(P:physical (actualWord p q t s u v)):
    val (actualWord p q t s u v)=if u then -basisState s t else basisState s t:=by
  obtain ⟨rfl,rfl⟩|⟨rfl,rfl⟩:=force_a_locations p q t s u v h P
  · cases u <;>cases v
    · contradiction
    · rfl
    · rw [actualWord_c3_swap];rfl
    · contradiction
  · rw [actualWord_a_swap]
    cases u <;>cases v
    · contradiction
    · rfl
    · rw [actualWord_c3_swap];rfl
    · contradiction

#print axioms normalize_occupied
#print axioms actualWord_pauli
end AdS5CFT4.Perturbative.HarmonicCut.SL21
