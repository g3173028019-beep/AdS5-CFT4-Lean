import AdS5CFT4.SUSY.HarmonicGramTransport
/-! Positive Gram on actual unrestricted two-singleton Fock,
transported from the previously measured FullMixed model.
Unit normalization of all fermionic oscillator modes is
independently verified by the exact scale-weight relation. -/
noncomputable section
namespace AdS5CFT4.SUSY.HarmonicPair
open scoped Classical

def gram (u v:PairFock):ℂ:=FullMixed.gram (pairEq u) (pairEq v)
def gramRight (u:PairFock):PairFock→ₗ[ℂ]ℂ:=
  (FullMixed.gramRight (pairEq u)).comp pairEq.toLinearMap
def Adj (A B:PairOp):Prop:=∀u v,gram (A u) v=gram u (B v)

theorem gram_hermitian (u v:PairFock):star (gram u v)=gram v u:=FullMixed.gram_hermitian _ _
theorem gram_nonneg (u:PairFock):0≤(gram u u).re:=FullMixed.gram_nonneg _
theorem gram_positive (u:PairFock) (h:u≠0):0<(gram u u).re:=by
  apply FullMixed.gram_positive
  intro E
  exact h (pairEq.injective (E.trans (map_zero pairEq).symm))
@[simp] lemma gram_add_right(u v w:PairFock):gram u (v+w)=gram u v+gram u w:=by simp [gram,FullMixed.gram_add_right]
lemma gram_add_left(u v w:PairFock):gram (u+v) w=gram u w+gram v w:=by simp [gram,FullMixed.gram_add_left]
lemma gram_smul_right(z:ℂ)(u v:PairFock):gram u (z • v)=z*gram u v:=by simp [gram,FullMixed.gram_smul_right]
lemma gram_smul_left(z:ℂ)(u v:PairFock):gram (z • u) v=star z*gram u v:=by simp [gram,FullMixed.gram_smul_left]
lemma gram_sub_right(u v w:PairFock):gram u (v-w)=gram u v-gram u w:=by simp [gram,FullMixed.gram_sub_right]
lemma gram_sub_left(u v w:PairFock):gram (u-v) w=gram u w-gram v w:=by simp [gram,FullMixed.gram_sub_left]
@[simp] lemma gram_zero_left(v:PairFock):gram 0 v=0:=by simp [gram]
@[simp] lemma gram_zero_right(v:PairFock):gram v 0=0:=by simp [gram]

theorem Adj_symm {A B:PairOp}(h:Adj A B):Adj B A:=by
  intro u v
  simpa only [gram_hermitian] using (congrArg star (h v u)).symm

theorem Adj_mul {A B C D:PairOp}(h:Adj A B)(k:Adj C D):Adj (A*C) (D*B):=by
  intro u v
  change gram (A (C u)) v=gram u (D (B v))
  rw [h,k]

theorem Adj_sub {A B C D:PairOp}(h:Adj A B)(k:Adj C D):Adj (A-C) (B-D):=by
  intro u v
  simp only [LinearMap.sub_apply,gram_sub_left,gram_sub_right,h u v,k u v]

theorem BC_Adj (s:Bool) (i:BI):Adj (BC s i) (BA s i):=by
  intro u v
  have E:=LinearMap.congr_fun (pair_BC_read s i) u
  have F:=LinearMap.congr_fun (pair_BA_read s i) v
  change pairEq (BC s i u)=FullMixed.BC (bIndex (s,i)) (pairEq u) at E
  change pairEq (BA s i v)=FullMixed.BA (bIndex (s,i)) (pairEq v) at F
  rw [gram,gram,E,F]
  exact FullMixed.BC_adjoint (bIndex (s,i)) _ _

lemma fs_weight (p:FullMixed.Odd 8 1):star (fs p)*(DerivativeFermion.mjWeight p:ℂ)=(fs p)⁻¹ := by
  have W:0<DerivativeFermion.mjWeight p:=DerivativeFermion.radialWeight_pos _
  have N:((Real.sqrt (DerivativeFermion.mjWeight p):ℝ):ℂ)≠0:=by exact_mod_cast (Real.sqrt_pos.2 W).ne'
  unfold fs
  simp only [map_inv₀,Complex.star_def,Complex.conj_ofReal,inv_inv]
  field_simp [N]
  exact_mod_cast (Real.sq_sqrt W.le).symm

theorem FC_Adj (s:Bool) (i:Fin 4):Adj (FC s i) (FA s i):=by
  intro u v
  have E:=LinearMap.congr_fun (pair_FC_read s i) u
  have F:=LinearMap.congr_fun (pair_FA_read s i) v
  let p:=fIndex (s,i)
  change pairEq (FC s i u)=fs p • FullMixed.FCraw p (pairEq u) at E
  change pairEq (FA s i v)=(fs p)⁻¹ • FullMixed.FAraw p (pairEq v) at F
  rw [gram,gram,E,F,FullMixed.gram_smul_left,FullMixed.FCraw_adjoint p,
    LinearMap.smul_apply,FullMixed.gram_smul_right,FullMixed.gram_smul_right,←mul_assoc,fs_weight]

def annihilateOp (x:Leg):PairOp :=
  match x.2 with
  | .a i=>BA x.1 (.inl i)
  | .b i=>BA x.1 (.inr i)
  | .c i=>FA x.1 i

theorem creator_Adj (x:Leg):Adj (createOp x) (annihilateOp x):=by
  obtain ⟨s,c⟩:=x
  cases c with
  | a i=>exact BC_Adj s (.inl i)
  | b i=>exact BC_Adj s (.inr i)
  | c i=>exact FC_Adj s i

lemma annihilateVac (x:Leg):annihilateOp x vacuum=0:=by
  obtain ⟨s,c⟩:=x
  cases c <;> simp [annihilateOp,vacuum,CliffordAlgebra.contractLeft_one]

lemma gram_vacuum_create (x:Leg) (v:PairFock):gram vacuum (createOp x v)=0:=by
  rw [←Adj_symm (creator_Adj x),annihilateVac,gram_zero_left]

theorem adjoint_from_words (A B:PairOp)
    (h:∀xs:List Leg,∀v:PairFock,gram (A (wordVal xs)) v=gram (wordVal xs) (B v)) : Adj A B:=by
  intro u v
  have E:(gramRight v).comp A=gramRight (B v):=by
    apply basis.ext
    intro o
    change gram v (A (basis o))=gram (B v) (basis o)
    rw [←actual_basis_word]
    simpa only [gram_hermitian] using congrArg star (h (basisWord o) v)
  have F:=LinearMap.congr_fun E u
  change gram v (A u)=gram (B v) u at F
  simpa only [gram_hermitian] using congrArg star F

#print axioms gram_positive
#print axioms BC_Adj
#print axioms FC_Adj
#print axioms adjoint_from_words
end AdS5CFT4.SUSY.HarmonicPair
