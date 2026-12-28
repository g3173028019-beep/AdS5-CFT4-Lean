import AdS5CFT4.Moduli.D3GreenExpansion
import AdS5CFT4.Moduli.D3CoulombMoments

/-! Independent finite-rank strip: the polynomial read from the
arbitrarily oriented *actual* multipole of the ten-dimensional IIB
solution has its complex null-polarization fixed by the matrix
single-trace on the classical SYM vacuum. -/
noncomputable section
namespace AdS5CFT4.Moduli.Multipoles
open Matrix Complex Real Finset
open scoped BigOperators
def realDirection (o:FiveSphere):Polar := fun i↦((o:D3Transverse) i:ℂ)
theorem dir_norm (o:FiveSphere) : qsq (realDirection o)=1 := by
  have w:transverseSq (o:D3Transverse)=1:=by rw [transverseSq_norm,norm_eq_of_mem_sphere,one_pow]
  unfold qsq realDirection; exact_mod_cast w
theorem dir_dot (o:FiveSphere) (p:D3Transverse) : dotq (realDirection o) p=(inner ℝ (o:D3Transverse) p:ℝ) := by
  rw [PiLp.inner_apply]; simp [dotq,realDirection,Real.inner_apply,mul_comm]

theorem multicentre_exterior {K:ℕ} (h:ℝ) (P:Fin K→D3Transverse) (Q:Fin K→ℝ)
    (o:FiveSphere) {R:ℝ} (r:∀a,‖P a‖<R):
    HasSum (fun n:ℕ↦moment P Q (realDirection o) n*((1/R:ℝ):ℂ)^n)
      ((R^4*(multiWarp h P Q (R • (o:D3Transverse))-h):ℝ):ℂ) := by
  have ea(a:Fin K):= (single_Green_exterior o (P a) (r a)).mul_left (Q a:ℂ)
  have fs:=hasSum_sum (s:=Finset.univ) (fun a _↦ea a)
  convert fs using 1
  · funext n; simp only [moment,dir_norm,one_mul,dir_dot,Finset.sum_mul,Finset.sum_apply]
    apply Finset.sum_congr rfl; intro a _; ring
  · simp [multiWarp,Finset.mul_sum]; apply Finset.sum_congr rfl; intro a _; ring

theorem distinct_ranks_dictionary {N:ℕ} {g:ℝ} (hg:g≠0) (X:Scalars N) (herm:HermitianScalars X)
    (vac:scalarPotential g X=0) (gs α h:ℝ) :
    ∃x:Positions N,GaugeEquivalent X (diagonalScalars x) ∧
    (∀(o:FiveSphere) (R:ℝ), (∀a,‖branePosition α (x a)‖<R)→
      HasSum (fun n:ℕ↦moment (fun a↦branePosition α (x a)) (fun _↦d3Charge gs α 1) (realDirection o) n*
        ((1/R:ℝ):ℂ)^n)
        ((R^4*(multiWarp h (fun a↦branePosition α (x a)) (fun _↦d3Charge gs α 1) (R • (o:D3Transverse))-h):ℝ):ℂ)) ∧
    (∀(q:Polar),qsq q=0→∀k:ℕ,moment (fun a↦branePosition α (x a)) (fun _↦d3Charge gs α 1) q k=
      (d3Charge gs α 1:ℂ)*(k+1:ℂ)*(2*(stringScale α:ℂ))^k*vev q X k) := by
  obtain ⟨x,hx,qd⟩:=actual_vacuum_dictionary hg X herm vac gs α
  exact ⟨x,hx,fun o _ rext↦multicentre_exterior h _ _ o rext,qd⟩

#print axioms distinct_ranks_dictionary
end AdS5CFT4.Moduli.Multipoles
