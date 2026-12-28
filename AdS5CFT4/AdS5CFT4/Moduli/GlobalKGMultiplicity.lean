import AdS5CFT4.Moduli.GlobalKGAngularGeometry
/-! The scalar normal-mode angular space is represented faithfully
by real-sphere restrictions of solid harmonic polynomials. At radial
energy level k, the sum over k=2n+l of the actual harmonic multiplicities
equals the homogeneous rank of four translation generators. This is
the scalar long-module descendant counting check, not a claim that
an abstract interacting CFT Hilbert space has been constructed. -/
noncomputable section
namespace AdS5CFT4.Moduli.GlobalKG.Angular
open MvPolynomial Set Finset
open scoped BigOperators
abbrev SpherePoint:={x:V//dot x x=1}
def restriction(l:ℕ):Harmonic l→ₗ[ℂ](SpherePoint→ℂ) where
  toFun p x:=evalReal p.val.val x.val
  map_add' p q:=by ext x;exact map_add (eval (castV x.val)) p.val.val q.val.val
  map_smul' a p:=by
    ext x
    unfold evalReal
    simp

private theorem polar_form(v:V):∃(r:ℝ)(x:SpherePoint),v=r • x.val:=by
  have A:0≤dot v v:=by
    unfold dot
    exact sum_nonneg (fun i hi=>mul_self_nonneg (v i))
  by_cases h:dot v v=0
  · have z(i:Axis):v i=0:=by
      have le:v i*v i≤dot v v:=by
        unfold dot
        exact single_le_sum (fun j hj=>mul_self_nonneg (v j)) (mem_univ i)
      rw [h] at le
      nlinarith
    let x:V:=fun i=>if i=0 then 1 else 0
    have hx:dot x x=1:=by simp [dot,x]
    refine ⟨0,⟨x,hx⟩,?_⟩
    ext i
    simp [z i]
  · let r:=Real.sqrt (dot v v)
    have rp:0<r:=Real.sqrt_pos.2 (lt_of_le_of_ne A (Ne.symm h))
    have rsq:r^2=dot v v:=Real.sq_sqrt A
    let x:V:=fun i=>v i/r
    have hx:dot x x=1:=by
      calc
        dot x x=dot v v/r^2:=by
          unfold dot x
          rw [Finset.sum_div]
          apply sum_congr rfl
          intro i hi
          rw [div_mul_div_comm,pow_two]
        _=1:=by rw [←rsq];exact div_self (pow_ne_zero _ rp.ne')
    refine ⟨r,⟨x,hx⟩,?_⟩
    ext i
    change v i=r*(v i/r)
    field_simp [rp.ne']

theorem real_sphere_restriction_injective(l:ℕ):Function.Injective (restriction l):=by
  intro p q hp
  apply Subtype.ext
  apply Subtype.ext
  apply MvPolynomial.funext_set (fun _:Axis=>Set.range Complex.ofReal)
      (fun _=>Set.infinite_range_of_injective Complex.ofReal_injective)
  intro z hz
  have h(i:Axis):z i∈Set.range Complex.ofReal:=hz i (Set.mem_univ i)
  choose v hv using h
  have e:z=castV v:=by funext i;exact (hv i).symm
  rw [e]
  obtain ⟨r,x,hv'⟩:=polar_form v
  rw [hv']
  have scale:castV (r • x.val)=(r:ℂ) • castV x.val:=by
    funext i
    simp [castV]
  rw [scale,p.val.property.eval_smul,q.val.property.eval_smul]
  congr 1
  exact congrFun hp x

def SphericalLayer(l:ℕ):Submodule ℂ (SpherePoint→ℂ):=(restriction l).range
theorem actual_sphere_rank(l:ℕ):Module.finrank ℂ (SphericalLayer l)=(l+1)^2:=by
  unfold SphericalLayer
  rw [LinearMap.finrank_range_of_inj (real_sphere_restriction_injective l),angular_multiplicity]

def levelCount(k:ℕ):ℕ:=∑n∈range (k/2+1),(k-2*n+1)^2
theorem levelCount_succ2(k:ℕ):levelCount (k+2)=levelCount k+(k+3)^2:=by
  unfold levelCount
  rw [show (k+2)/2+1=k/2+1+1 by omega,sum_range_succ']
  have h:(∑n∈range (k/2+1),(k+2-2*(n+1)+1)^2)=∑n∈range (k/2+1),(k-2*n+1)^2:=by
    apply sum_congr rfl
    intro n hn
    rw [show k+2-2*(n+1)=k-2*n by omega]
  rw [h]
  simp only [Nat.mul_zero,Nat.sub_zero,show k+2+1=k+3 by omega]

theorem actual_descendant_count(k:ℕ):levelCount k=(k+3).choose 3:=by
  induction k using Nat.twoStepInduction with
  | zero=>decide
  | one=>decide
  | more k ih _ =>
    rw [levelCount_succ2,ih]
    have e:((k+3).choose 3:ℚ)+((k:ℚ)+3)^2=((k+5).choose 3:ℚ):=by
      rw [show k+5=k+2+3 by omega,choose3,choose3]
      push_cast;ring
    exact_mod_cast e

theorem bulk_scalar_vs_translation_shell(k:ℕ):
    (∑n∈range (k/2+1),Module.finrank ℂ (SphericalLayer (k-2*n)))=
      Module.finrank ℂ (Shell k):=by
  simp_rw [actual_sphere_rank,shell_rank]
  exact actual_descendant_count k

#print axioms real_sphere_restriction_injective
#print axioms actual_sphere_rank
#print axioms actual_descendant_count
#print axioms bulk_scalar_vs_translation_shell
end AdS5CFT4.Moduli.GlobalKG.Angular
