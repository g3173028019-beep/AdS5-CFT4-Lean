import AdS5CFT4.Localization.ChiralArbitraryWilson
/-! # Exhaustive finite-rank occupation classification for the mixed loop
Every injective occupation is vacuum, a single particle-hole
configuration (with its true permutation sign), or has two
outside-sea levels and exactly zero mixed overlap. The missing
hole is constructed from actual finite cardinality, rather than
assumed by an abstract Young-diagram label.
-/
noncomputable section
open Real MeasureTheory Finset
namespace AdS5CFT4.Localization.ChiralArbitrary
open ChiralSlater ChiralFermiEdge ChiralExcitedGram
theorem missing_label{N:ℕ}(a:Fin N→ℕ)(h:Fin N)(H:N≤a h):
    ∃j:Fin N,∀i:Fin N,a i≠j.val:=by
  classical
  by_contra! F
  choose b B using F
  have I:Function.Injective b:=by
    intro i j e
    apply Fin.ext
    exact (B i).symm.trans ((congrArg a e).trans (B j))
  obtain ⟨j,e⟩:=Finite.surjective_of_injective I h
  have E:=B j
  rw [e] at E
  omega

theorem vacuum_permutation{N:ℕ}(a:Fin N→ℕ)(A:Function.Injective a)(H:∀i,a i<N):
    ∃p:Equiv.Perm (Fin N),a=Fin.val ∘ p:=by
  let f:Fin N→Fin N:=fun i↦⟨a i,H i⟩
  have I:Function.Injective f:=fun i j e↦A (congrArg Fin.val e)
  let p:=Equiv.ofBijective f ⟨I,Finite.surjective_of_injective I⟩
  exact ⟨p,rfl⟩

theorem one_high_permutation{N:ℕ}(a:Fin N→ℕ)(A:Function.Injective a)(h:Fin N)
    (H:N≤a h)(L:∀i,i≠h→a i<N):
    ∃j:Fin N,∃J:ℕ,∃p:Equiv.Perm (Fin N),
      N≤j.val+J ∧ a=level j J ∘ p:=by
  classical
  obtain ⟨j,M⟩:=missing_label a h H
  let b(i:Fin N):Fin N:=if e:i=h then j else ⟨a i,L i e⟩
  have Bh:b h=j:=by simp [b]
  have Bl(i:Fin N)(E:i≠h):(b i).val=a i:=by simp [b,E]
  have Bj(i:Fin N)(E:i≠h):b i≠j:=by
    intro e
    exact M i ((Bl i E).symm.trans (congrArg Fin.val e))
  have I:Function.Injective b:=by
    intro i k e
    by_cases E:i=h
    · subst i
      by_contra K
      exact Bj k (fun q↦K q.symm) (e.symm.trans Bh)
    · by_cases K:k=h
      · subst k
        exact (Bj i E (e.trans Bh)).elim
      · exact A ((Bl i E).symm.trans ((congrArg Fin.val e).trans (Bl k K)))
  let p:=Equiv.ofBijective b ⟨I,Finite.surjective_of_injective I⟩
  let J:=a h-j.val
  have E:j.val+J=a h:=by unfold J;omega
  refine ⟨j,J,p,by omega,?_⟩
  funext i
  change a i=level j J (b i)
  by_cases T:i=h
  · subst i;rw [Bh];simp [level,E]
  · rw [level,if_neg (Bj i T),Bl i T]

theorem vacuum_overlap{N:ℕ}(hN:0 < N)(t:ℝ):
    mixed (Fin.val : Fin N→ℕ) t=(N:ℝ)*wilson N t:=by
  unfold mixed
  rw [integral_weylMeasure]
  have E(x:cartan N):weylWeight x*(localWave (Fin.val : Fin N→ℕ) x*(∑i:Fin N,exp (t*x i)))=
      ∑i:Fin N,sourceWeight (singleSource i t) x:=by
    rw [←mul_assoc,density]
    change S (ground N) x*S (ground N) x*(∑i:Fin N,exp (t*x i))=_
    rw [vacuum,←pow_two]
    simp only [sourceWeight_single,←mul_sum,weylWeight]
  simp_rw [E]
  rw [integral_finsetSum _ (fun i _↦integrable_sourceWeight (singleSource i t))]
  unfold wilson sourceIntegral
  have P:0<(N:ℝ):=by exact_mod_cast hN
  field_simp [(partition_pos N).ne',P.ne']

theorem all_occupations{N:ℕ}(hN:0 < N)(a:Fin N→ℕ)(A:Function.Injective a)(t:ℝ):
    (∃p:Equiv.Perm (Fin N),a=Fin.val ∘ p ∧ mixed a t=eps p*(N:ℝ)*wilson N t) ∨
    (∃j:Fin N,∃J:ℕ,∃p:Equiv.Perm (Fin N),N≤j.val+J ∧ a=level j J ∘ p ∧
      mixed a t=eps p*exp (t^2/2)*t^J*assoc j J (t^2)) ∨
    (∃i j:Fin N,i≠j ∧ N≤a i ∧ N≤a j ∧ mixed a t=0):=by
  classical
  by_cases H:∀i:Fin N,a i<N
  · obtain ⟨p,E⟩:=vacuum_permutation a A H
    left
    refine ⟨p,E,?_⟩
    rw [E,permuted_mixed,vacuum_overlap hN]
    ring
  · push_neg at H
    obtain ⟨h,Hi⟩:=H
    right
    by_cases L:∀i:Fin N,i≠h→a i<N
    · obtain ⟨j,J,p,B,E⟩:=one_high_permutation a A h Hi L
      left
      exact ⟨j,J,p,B,E,E ▸ actual_single_hook p j J B t⟩
    · push_neg at L
      obtain ⟨j,D,Hj⟩:=L
      right
      exact ⟨j,h,D,Hj,Hi,two_high_mixed_zero a D Hj Hi t⟩
#print axioms missing_label
#print axioms one_high_permutation
#print axioms all_occupations
end AdS5CFT4.Localization.ChiralArbitrary
