import AdS5CFT4.Localization.BetaIrreducibleCenter
/-! For a primitive root of order k, any actual simple finite-color
q-commuting triple with X,Y nonzero has dimension exactly k. The
cyclic orbit span is a true common invariant subspace, using scalar
central Y^k and XYZ from the actual irreducibility instead of
assuming a minimal-rank clock ansatz. -/
noncomputable section
open Module LinearMap Function
namespace AdS5CFT4.Localization.BetaOrbit

lemma span_invariant{d k:ℕ}(v:Fin k → V d)(X:E d)
    (H:∀i,X (v i)∈Submodule.span ℂ (Set.range v)):
    invariant (Submodule.span ℂ (Set.range v)) X:=by
  intro w W
  induction W using Submodule.span_induction with
  | mem x h=>obtain ⟨i,rfl⟩:=h;exact H i
  | zero=>simp
  | add a b A B IH JH=>rw [map_add];exact Submodule.add_mem _ IH JH
  | smul r a A IH=>rw [map_smul];exact Submodule.smul_mem _ _ IH

lemma inverse_preserve{d:ℕ}(W:Submodule ℂ (V d))(A B:E d)(s:ℂ)
    (I:Injective A)(H:invariant W A)(AB:A*B=s • (1:E d)):invariant W B:=by
  let A':W →ₗ[ℂ] W:=A.restrict H
  have AI:Injective A':=by
    intro u v E
    apply Subtype.ext
    apply I
    exact congrArg Subtype.val E
  have AS:Surjective A':=LinearMap.injective_iff_surjective.mp AI
  intro w W0
  obtain ⟨u,U⟩:=AS ⟨s • w,Submodule.smul_mem W s W0⟩
  have U':A u.val=s • w:=congrArg Subtype.val U
  have B':A (B w)=s • w:=by
    have H:=congrArg (fun T:E d=>T w) AB
    simpa using H
  rw [I (B'.trans U'.symm)]
  exact u.property

theorem rational_simple_rank(n k:ℕ){q:ℂ}(Q:IsPrimitiveRoot q k)(K:0 < k)
    {X Y Z:E (n+1)}(F:fRelations q X Y Z)(I:irreducible X Y Z)
    (XI:Injective X)(YI:Injective Y):n+1=k:=by
  obtain ⟨l,L⟩:=X.exists_eigenvalue
  obtain ⟨v,HV⟩:=L.exists_hasEigenvector
  have V0:=HV.2
  have L0:=eigenvalue_nonzero XI V0 HV.apply_eq_smul
  have LI:=orbit_independent Q F.1 YI V0 L0 HV.apply_eq_smul
  obtain ⟨s,S⟩:=scalar_power n k Q.pow_eq_one F I
  obtain ⟨t,T⟩:=scalar_xyz n F I
  let b:Fin k → V (n+1):=fun i=>orbit Y v i.val
  let W:=Submodule.span ℂ (Set.range b)
  have Bin(i:Fin k):b i∈W:=Submodule.subset_span (Set.mem_range_self i)
  have XV:invariant W X:=by
    apply span_invariant
    intro i
    change X (orbit Y v i.val) ∈ W
    rw [orbit_eigen F.1 HV.apply_eq_smul]
    exact Submodule.smul_mem W _ (Bin i)
  have YV:invariant W Y:=by
    apply span_invariant
    intro i
    change Y (orbit Y v i.val)∈W
    rw [←orbit_succ]
    by_cases J:i.val+1 < k
    · exact Bin ⟨i.val+1,J⟩
    · have E:i.val+1=k:=by omega
      rw [E,orbit,S]
      have V:v∈W:=by simpa [b,orbit_zero] using Bin ⟨0,K⟩
      exact Submodule.smul_mem W _ V
  have AV:invariant W (X*Y):=by
    intro w w0
    exact XV _ (YV w w0)
  have AI:Injective (X*Y):=XI.comp YI
  have ZV:invariant W Z:=inverse_preserve W (X*Y) Z t AI AV T
  rcases I W XV YV ZV with E|E
  · have V:v∈W:=by simpa [b,orbit_zero] using Bin ⟨0,K⟩
    rw [E,Submodule.mem_bot] at V
    exact False.elim (V0 V)
  · have G:Module.finrank ℂ W=k:=by
      have H:LinearIndependent ℂ b:=LI
      simpa [W] using (finrank_span_eq_card H)
    rw [E,finrank_top] at G
    simpa [V] using G

#print axioms rational_simple_rank
end AdS5CFT4.Localization.BetaOrbit
