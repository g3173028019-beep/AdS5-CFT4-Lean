import AdS5CFT4.SUSY.SFoldSpin

/-! Selected local S-fold projection on the original genuine
16-complex IIB Killing-spinor initial data. It fixes exactly
the three flavor columns, with four complex independent AdS
spinor parameters each; actual local 24 real parameter count.
A global quotient, full F-theory construction or quantum
N=3 SCFT is explicitly not inferred from this projection. -/
noncomputable section
open Matrix BigOperators
namespace AdS5CFT4.SUSY.SFold
open SpatialTwist IIBSpin BetaSUSY

def tripletData:Submodule ℝ V16 where
 carrier:={v|∀j,coef (column v j) true true=0}
 zero_mem':=by intro j;simp [column,coef]
 add_mem':=by
  intro x y hx hy j
  change coef (column x j+column y j) true true=0
  rw [←coefLin_apply,map_add,coefLin_apply,coefLin_apply,hx j,hy j,add_zero]
 smul_mem':=by
  intro c x hx j
  change coef ((c:ℂ) • column x j) true true=0
  rw [←coefLin_apply,map_smul,coefLin_apply,hx j,smul_zero]

theorem physical_fixed{a b:ℝ}(hu:a^2+b^2=1)(hn:hphase a b^4≠1)(v:V16):
 sK (combined a b) *ᵥ v=v↔v∈tripletData:=by
 constructor
 · intro E j
   exact (exact_triplet hu hn (column v j)).mp (by rw [←sK_column,E])
 · intro H
   have E(j:SchurKK.Spin):column (sK (combined a b) *ᵥ v) j=column v j:=by
    rw [sK_column]
    exact (exact_triplet hu hn _).mpr (H j)
   ext p
   exact congrFun (E p.2) p.1

abbrev Params:=Fin 3→V4
def tripBasis(i:Fin 3):V4:=![basis false false,basis false true,basis true false] i
def writeTriplet(p:Params):V16:=fun ij=>∑k:Fin 3,p k ij.2 * tripBasis k ij.1
def readTriplet(v:V16):Params:=fun k j=>
 ![coef (column v j) false false,coef (column v j) false true,coef (column v j) true false] k
lemma column_write(p:Params)(j:SchurKK.Spin):
 column (writeTriplet p) j=p 0 j • basis false false+p 1 j • basis false true+p 2 j • basis true false:=by
 ext i
 simp [column,writeTriplet,tripBasis,Fin.sum_univ_three,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
lemma write_mem(p:Params):writeTriplet p∈tripletData:=by
 intro j
 rw [column_write,←coefLin_apply,map_add,map_add,map_smul,map_smul,map_smul]
 simp [coefLin_apply,coefficient_test]
lemma read_write(p:Params):readTriplet (writeTriplet p)=p:=by
 funext k j
 fin_cases k <;>
  simp only [readTriplet,Fin.isValue,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,column_write,←coefLin_apply,map_add,map_smul] <;>
  simp [coefLin_apply,coefficient_test]
lemma write_read(v:tripletData):writeTriplet (readTriplet v.val)=v.val:=by
 ext ij
 have H:=basis_complete (column v.val ij.2)
 simp_rw [bool_sum] at H
 have Z:coef (column v.val ij.2) true true=0:=v.property ij.2
 rw [Z,zero_smul,add_zero] at H
 have E:=congrFun H ij.1
 simpa [Pi.add_apply,Pi.smul_apply,smul_eq_mul,writeTriplet,readTriplet,tripBasis,
   Fin.sum_univ_three,column,add_assoc] using E

def tripletEquiv:Params≃ₗ[ℝ]tripletData where
 toFun p:=⟨writeTriplet p,write_mem p⟩
 invFun v:=readTriplet v.val
 left_inv:=read_write
 right_inv v:=Subtype.ext (write_read v)
 map_add' p q:=by
  apply Subtype.ext
  ext ij
  simp [writeTriplet,Pi.add_apply,add_mul,Finset.sum_add_distrib]
 map_smul' c p:=by
  apply Subtype.ext
  ext ij
  simp [writeTriplet,Pi.smul_apply,Complex.real_smul,Finset.mul_sum,mul_assoc]

theorem real_dim:Module.finrank ℝ tripletData=24:=by
 rw [←LinearEquiv.finrank_eq tripletEquiv,Module.finrank_pi_fintype,Module.finrank_pi_fintype]
 norm_num [Complex.finrank_real_complex,Fintype.card_sum]
theorem actual_initial(p q:tripletData)
 (E:packed p.val 0 1=packed q.val 0 1):p=q:=Subtype.ext (all_initial E)
#print axioms physical_fixed
#print axioms real_dim
#print axioms actual_initial
end AdS5CFT4.SUSY.SFold
