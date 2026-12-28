import AdS5CFT4.Moduli.D3Gegenbauer
import AdS5CFT4.Moduli.OrbitSpace

/-! Finite-N Coulomb-branch single traces, for the *non-diagonal*
six Hermitian matrices modulo U(N) or SU(N). Their null SO(6)
polarization is compared against the homogeneous polynomial continuation
of the D3 Green moment. No harmonic angular label is counted as a QFT
correlation function. -/
noncomputable section
namespace AdS5CFT4.Moduli.Multipoles
open Matrix
open scoped BigOperators
abbrev Polar:=Fin 6→ℂ
def qsq(q:Polar):ℂ := ∑i,q i^2
def dotq(q:Polar) (p:D3Transverse):ℂ := ∑i,q i*(p i:ℂ)
def chiralScalar {N:ℕ} (q:Polar) (X:Scalars N):Color N := ∑i,q i • X i
def vev {N:ℕ} (q:Polar) (X:Scalars N) (k:ℕ):ℂ := ((chiralScalar q X)^k).trace
def polarRoot(q:Polar) (y:RealSix):ℂ := ∑i,q i*(y i:ℂ)
def moment {K:ℕ} (P:Fin K→D3Transverse) (Q:Fin K→ℝ) (q:Polar) (k:ℕ):ℂ :=
  ∑a,(Q a:ℂ)*gegen k (dotq q (P a)) (qsq q*(‖P a‖^2:ℝ))

theorem gauge_vev {N:ℕ} {X Y:Scalars N} (g:GaugeEquivalent X Y) (q:Polar) (k:ℕ) :
    vev q X k=vev q Y k := by
  obtain ⟨U,h⟩:=g
  have conj:SemiconjBy U.val (chiralScalar q Y) (chiralScalar q X) := by
    unfold SemiconjBy chiralScalar; rw [Matrix.mul_sum,Matrix.sum_mul]
    apply Finset.sum_congr rfl; intro i _; simp [Matrix.mul_smul,Matrix.smul_mul,h]
  have pk:=conj.pow_right k
  calc
    _ = (((chiralScalar q X)^k)*U.val*star U.val).trace := by
      rw [Matrix.mul_assoc,Unitary.mul_star_self_of_mem U.property,mul_one]; rfl
    _ = (star U.val*(U.val*((chiralScalar q Y)^k))).trace := by rw [Matrix.trace_mul_comm,pk.eq]
    _ = _ := by rw [←Matrix.mul_assoc,Matrix.UnitaryGroup.star_mul_self,one_mul]; rfl

theorem diagonal_vev {N:ℕ} (x:Positions N) (q:Polar) (k:ℕ) :
    vev q (diagonalScalars x) k=∑a,polarRoot q (x a)^k := by
  have eqn: chiralScalar q (diagonalScalars x)=diagonal fun a↦polarRoot q (x a) := by
    ext a b
    by_cases e:a=b
    · subst b; simp [chiralScalar,diagonalScalars,polarRoot,Matrix.sum_apply,smul_eq_mul]
    · simp [chiralScalar,diagonalScalars,polarRoot,Matrix.sum_apply,Matrix.diagonal_apply,e]
  rw [vev,eqn,Matrix.diagonal_pow,Matrix.trace_diagonal]; rfl

theorem brane_dot (α:ℝ) (q:Polar) (x:RealSix):dotq q (branePosition α x)=stringScale α*polarRoot q x := by
  simp only [dotq,branePosition,scalarCoordinates,PiLp.smul_apply,smul_eq_mul,Complex.ofReal_mul,
    polarRoot,Finset.mul_sum]
  apply Finset.sum_congr rfl; intro i _; ring

/-- All k, finite N. Charge and separation are independently the D3
quantum and the stretched-string/Coulomb dictionary. The result compares
stripped geometric moments, not the interacting renormalized 1pt values. -/
theorem finite_N_harmonic_trace {N:ℕ} (gs α:ℝ) (q:Polar) (null:qsq q=0) (k:ℕ)
    (X:Scalars N) (x:Positions N) (diagX:GaugeEquivalent X (diagonalScalars x)) :
    moment (fun a↦branePosition α (x a)) (fun _↦d3Charge gs α 1) q k=
     (d3Charge gs α 1:ℂ)*(k+1:ℂ)*(2*(stringScale α:ℂ))^k*vev q X k := by
  rw [gauge_vev diagX q k,diagonal_vev]
  simp only [moment,null,zero_mul,null_gegen,brane_dot,Finset.mul_sum,mul_pow]
  apply Finset.sum_congr rfl; intro a _; ring

theorem actual_vacuum_dictionary {N:ℕ} {g:ℝ} (hg:g≠0) (X:Scalars N)
    (hh:HermitianScalars X) (hv:scalarPotential g X=0) (gs α:ℝ) :
    ∃x:Positions N,GaugeEquivalent X (diagonalScalars x) ∧
      ∀(q:Polar),qsq q=0→∀k:ℕ,moment (fun a↦branePosition α (x a)) (fun _↦d3Charge gs α 1) q k=
      (d3Charge gs α 1:ℂ)*(k+1:ℂ)*(2*(stringScale α:ℂ))^k*vev q X k := by
  obtain ⟨x,dx⟩:=scalarVacuum_diagonalizable hh hg hv
  exact ⟨x,dx,fun q h k↦finite_N_harmonic_trace gs α q h k X x dx⟩

#print axioms actual_vacuum_dictionary
end AdS5CFT4.Moduli.Multipoles
