import AdS5CFT4.Protected.AnalyticSpinTwoExpansion
/-! Two-point odd contractions. The raw vector pair is evaluated in
complementary internal indices with variables from opposite endpoints
(two minus signs from odd differences cancel). All raw top/raw vector
and raw top/raw top contractions vanish by actual fifth contraction
in the eight-independent-generator two-point algebra. -/
noncomputable section
namespace AdS5CFT4.Protected.Analytic
open AdS5CFT4.SUSY
def vvRead(F:G):G:=SUSY.insert (rCovector 3) (SUSY.insert (rCovector 1) (read 0 2 F))
lemma vvRead_top:vvRead top=-(1:G):=by
 unfold vvRead read top e SUSY.insert
 simp only [mul_assoc,CliffordAlgebra.contractLeft_ι_mul,CliffordAlgebra.contractLeft_ι,rCovector,rBasis,
 LinearMap.proj_apply,Pi.single_apply,zero_smul,one_smul,zero_sub,sub_zero,zero_mul,mul_zero,map_sub,map_neg,
 map_zero,map_smul,neg_zero,neg_neg]
 norm_num [Algebra.algebraMap_eq_smul_one,CliffordAlgebra.contractLeft_one]
lemma vvRead_one:vvRead (1:G)=0:=by unfold vvRead read SUSY.insert;rw [CliffordAlgebra.contractLeft_one];simp
lemma vvRead_add(F H:G):vvRead (F+H)=vvRead F+vvRead H:=by unfold vvRead read;simp only [map_add]
lemma vvRead_smul(c:ℂ)(F:G):vvRead (c • F)=c • vvRead F:=by unfold vvRead read;simp only [map_smul]
lemma vvRead_pair(i j:Fin 4):vvRead (e i*e j)=0:=by
 change vvRead (pair (rBasis i) (rBasis j))=0
 unfold vvRead
 rw [pair_coeff,map_smul,map_smul,show SUSY.insert (rCovector 1) (1:G)=0 from CliffordAlgebra.contractLeft_one _ _]
 simp
lemma vvRead_W(B:M):vvRead (W B)=0:=by
 unfold W
 simp only [vvRead_add,vvRead_smul,vvRead_pair,smul_zero,add_zero]
theorem raw_vector_pair(p:ℕ)(a:ℂ)(B:M):
 vvRead ((quadratic 1 a B)^p)=((p:ℂ)*((p:ℂ)+1)*a^2*B.det) • (1:G):=by
 rw [quadratic_power];unfold quadratic
 simp only [vvRead_add,vvRead_smul,vvRead_one,vvRead_W,vvRead_top,smul_zero,add_zero,zero_add,smul_neg]
 rw [←neg_smul];congr 1;ring
abbrev Odd8:=Fin 8→ℂ
abbrev E8:=ExteriorAlgebra ℂ Odd8
abbrev Cov8:=Module.Dual ℂ Odd8
def con(f:Cov8):E8→ₗ[ℂ] E8:=CliffordAlgebra.contractLeft (Q:=0) f
def fifth(f g h i j:Cov8)(F:E8):E8:=con j (con i (con h (con g (con f F))))
lemma fifth_one(f g h i j:Cov8):fifth f g h i j 1=0:=by
 unfold fifth con;rw [CliffordAlgebra.contractLeft_one];simp
lemma fifth_add(f g h i j:Cov8)(F H:E8):fifth f g h i j (F+H)=fifth f g h i j F+fifth f g h i j H:=by unfold fifth;simp only [map_add]
lemma fifth_smul(f g h i j:Cov8)(c:ℂ)(F:E8):fifth f g h i j (c • F)=c • fifth f g h i j F:=by unfold fifth;simp only [map_smul]
lemma fifth_pair(f g h i j:Cov8)(x y:Odd8):
 fifth f g h i j (ExteriorAlgebra.ι ℂ x*ExteriorAlgebra.ι ℂ y)=0:=by
 unfold fifth con
 simp only [CliffordAlgebra.contractLeft_ι_mul,CliffordAlgebra.contractLeft_ι,Algebra.algebraMap_eq_smul_one,
 mul_smul_comm,mul_one,map_smul,map_sub,map_zero,CliffordAlgebra.contractLeft_one,smul_zero,zero_sub,sub_zero,map_neg,neg_zero]
lemma fifth_four(f g h i j:Cov8)(a b c d:Odd8):
 fifth f g h i j (ExteriorAlgebra.ι ℂ a*ExteriorAlgebra.ι ℂ b*(ExteriorAlgebra.ι ℂ c*ExteriorAlgebra.ι ℂ d))=0:=by
 unfold fifth con
 simp only [mul_assoc,CliffordAlgebra.contractLeft_ι_mul,CliffordAlgebra.contractLeft_ι,Algebra.algebraMap_eq_smul_one,
 mul_smul_comm,mul_one,mul_sub,map_smul,map_sub,map_zero,CliffordAlgebra.contractLeft_one,smul_zero,zero_sub,sub_zero,map_neg,neg_zero]
/-- For every linear difference map into the independent endpoint
algebra, the propagator power contains no terms beyond degree four.
This verifies the vanishing contractions needed by norm projection. -/
theorem mapped_fifth_zero(p:ℕ)(a:ℂ)(B:M)(D:Odd→ₗ[ℂ] Odd8)(f g h i j:Cov8):
 fifth f g h i j (ExteriorAlgebra.map D ((quadratic 1 a B)^p))=0:=by
 rw [quadratic_power]
 unfold quadratic W top e
 simp only [map_add,map_mul,map_one,map_smul,ExteriorAlgebra.map_apply_ι,fifth_add,fifth_smul,fifth_one,fifth_pair,fifth_four,smul_zero,add_zero]
end AdS5CFT4.Protected.Analytic
#print axioms AdS5CFT4.Protected.Analytic.raw_vector_pair
#print axioms AdS5CFT4.Protected.Analytic.mapped_fifth_zero
