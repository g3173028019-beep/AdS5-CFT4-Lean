import AdS5CFT4.Moduli.TenS5ChiralE6Weights
noncomputable section
namespace AdS5CFT4.Moduli.ChiralE6
open Finset Matrix ChiralTTGeometry
open scoped Matrix BigOperators
def Dmat(d:Vec):M27:=diagonal (Dweight d)
def Dinv(d:Vec):M27:=diagonal (fun n=>(Dweight d n)⁻¹)
lemma actual_Dinverse(d:Vec):Dinv d*Dmat d=1 ∧ Dmat d*Dinv d=1:=by
 constructor <;>unfold Dinv Dmat <;>rw [diagonal_mul_diagonal] <;>ext i j <;>by_cases h:i=j
 all_goals first | subst j;simp [Matrix.diagonal,Matrix.one_apply,(actual_Dpos d i).ne'] | simp [Matrix.diagonal,Matrix.one_apply,h]
lemma actual_Dtranspose(d:Vec):(Dmat d)ᵀ=Dmat d ∧ (Dinv d)ᵀ=Dinv d:=by simp [Dmat,Dinv]
def kWeight(d:Vec)(g:Pair15)(n:Idx):ℝ:=(jSign g n:ℝ)*(Dweight d n/Dweight d (jPartner g n))
def K(d:Vec)(g:Pair15):M27:=mono (jPartner g) (kWeight d g)
/-- Actual original gauge generator dressed by diagonal scalar coset.
BHS X_[ab]=−J_ab/√2 in orthonormal ascending gauge slots; this K
uses ordinary J and its factor 1/2 is in the physical potential. -/
theorem actual_K_read(d:Vec)(g:Pair15):Dinv d*ordinaryJ g*Dmat d=K d g:=by
 ext i j;unfold Dinv Dmat;rw [Matrix.mul_diagonal,Matrix.diagonal_mul]
 unfold ordinaryJ K mono kWeight;by_cases h:i=jPartner g j
 · subst i;simp [div_eq_mul_inv] <;>ring
 · simp [h]
lemma actual_kw_sq(d:Vec)(tp:∀i,0<d i)(g:Pair15)(n:Idx):
 (kWeight d g n)^2=(if ratioSign g n=1 then (d (aOf g)/d (bOf g))^2 else 0)+(if ratioSign g n= -1 then (d (bOf g)/d (aOf g))^2 else 0):=by
 have H:((jSign g n:ℤ):ℝ)^2=((ratioSign g n:ℤ):ℝ)^2:=by exact_mod_cast (cert_j_sign g n).2.1
 unfold kWeight;rw [actual_ratio d tp,mul_pow,H]
 rcases (cert_j_sign g n).2.2 with h|h|h <;>simp [h,ratioValue]
lemma actual_posCountReal(g:Pair15):(∑n:Idx,if ratioSign g n=1 then (1:ℝ) else 0)=6:=by
 have H:=congrArg (fun n:ℕ=>(n:ℝ)) (cert_counts g).1
 unfold posCount at H;push_cast at H;exact H
lemma actual_negCountReal(g:Pair15):(∑n:Idx,if ratioSign g n= -1 then (1:ℝ) else 0)=6:=by
 have H:=congrArg (fun n:ℕ=>(n:ℝ)) (cert_counts g).2
 unfold negCount at H;push_cast at H;exact H
/-- Real anisotropic original tensor contraction: each rotation
has exactly six oriented ratio weights of either kind. -/
theorem actual_Knorm(d:Vec)(tp:∀i,0<d i)(g:Pair15):(K d g*(K d g)ᵀ).trace=6*((d (aOf g)/d (bOf g))^2+(d (bOf g)/d (aOf g))^2):=by
 unfold K;rw [actual_mono_frob]
 have E(n:Idx):(kWeight d g n)^2=(if ratioSign g n=1 then (1:ℝ) else 0)*(d (aOf g)/d (bOf g))^2+(if ratioSign g n= -1 then (1:ℝ) else 0)*(d (bOf g)/d (aOf g))^2:=by
   rw [actual_kw_sq d tp g n];by_cases h:ratioSign g n=1 <;>by_cases k:ratioSign g n= -1 <;>simp [h,k]
 simp_rw [E,sum_add_distrib,←sum_mul,actual_posCountReal,actual_negCountReal];ring
lemma actual_weighted_Knorm(d:Vec)(tp:∀i,0<d i)(g:Pair15):
 (Dweight d (.inl g))^2*(K d g*(K d g)ᵀ).trace=6*((d (aOf g))^4+(d (bOf g))^4):=by
 rw [actual_Dwedge d tp,actual_Knorm d tp];field_simp [(tp (aOf g)).ne',(tp (bOf g)).ne'] <;>ring
#print axioms actual_Dinverse
#print axioms actual_K_read
#print axioms actual_Knorm
#print axioms actual_weighted_Knorm
end AdS5CFT4.Moduli.ChiralE6
