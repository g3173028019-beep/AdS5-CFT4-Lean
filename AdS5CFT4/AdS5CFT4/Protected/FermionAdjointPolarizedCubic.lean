import AdS5CFT4.Protected.FermionAdjointCubicPosition
import AdS5CFT4.Protected.WeylPhysicalInversion
/-! Arbitrary two-spinor polarizations of the actual free
single-adjoint cubic, rather than just the selected matching basis
component. The original exterior contractions supply its tensor
coefficient, not a guessed spin covariance law. -/
noncomputable section
namespace AdS5CFT4.Protected.FermionTrace
open AdS5CFT4.Protected.Gaugino Matrix Finset Complex
open scoped Classical BigOperators ComplexConjugate
abbrev Spinor:=Bool→ℂ

def spinPair(u v:Spinor):ℂ:=conj (u false)*v false+conj (u true)*v true
def mix(M:SpinTransfer)(v:Spinor):Spinor:=fun s=>M s false*v false+M s true*v true
def polarVector {N:ℕ}(v:Spinor)(p:Color N):V (N*N):=
 v false • basis (spinColor p false)+v true • basis (spinColor p true)
def polarCovector {N:ℕ}(u:Spinor)(p:Color N):Module.Dual ℂ (V (N*N)):=
 conj (u false) • LinearMap.proj (R:=ℂ) (φ:=fun _ :Mode (N*N)=>ℂ) (spinColor p false)+
 conj (u true) • LinearMap.proj (spinColor p true)
def deltaSpin {N:ℕ}(u v:Spinor)(p q:Color N):ℂ:=spinPair u v*kr p q
lemma spin_mode_Kr {N:ℕ}(p q:Color N)(s t:Bool):kr (spinColor p s) (spinColor q t)=kr p q*kr s t:=by
 unfold spinColor
 rw [mode_kr]
 simp [kr,finProdFinEquiv.injective.eq_iff]
lemma polar_eval {N:ℕ}(u v:Spinor)(p q:Color N):polarCovector u p (polarVector v q)=deltaSpin u v p q:=by
 unfold polarCovector polarVector deltaSpin spinPair
 simp only [LinearMap.add_apply,LinearMap.smul_apply,map_add,map_smul,LinearMap.proj_apply,smul_eq_mul,basis,spin_mode_Kr]
 by_cases H:p=q
 · simp [kr,H];ring
 · simp [kr,H,Ne.symm H]

def pc {N:ℕ}(v:Spinor)(p:Color N)(f:Fock N):Fock N:=ExteriorAlgebra.ι ℂ (polarVector v p)*f
def pr {N:ℕ}(u:Spinor)(p:Color N):Fock N→ₗ[ℂ]Fock N:=CliffordAlgebra.contractLeft (polarCovector u p)
lemma polar_CAR {N:ℕ}(u v:Spinor)(p q:Color N)(f:Fock N):
 pr u p (pc v q f)=deltaSpin u v p q • f-pc v q (pr u p f):=by
 unfold pr pc;rw [CliffordAlgebra.contractLeft_ι_mul,polar_eval]
lemma polar_vac {N:ℕ}(u:Spinor)(p:Color N):pr u p (1:Fock N)=0:=by unfold pr;simp only [CliffordAlgebra.contractLeft_one]
lemma pc_smul {N:ℕ}(v:Spinor)(p:Color N)(r:ℂ)(f:Fock N):pc v p (r • f)=r • pc v p f:=by unfold pc;exact mul_smul_comm _ _ _
lemma pc_sub {N:ℕ}(v:Spinor)(p:Color N)(f g:Fock N):pc v p (f-g)=pc v p f-pc v p g:=by unfold pc;rw [mul_sub]
lemma pOne {N:ℕ}(u v:Spinor)(p q:Color N):pr u p (pc v q 1)=deltaSpin u v p q • (1:Fock N):=by
 rw [polar_CAR,polar_vac];simp [pc]

def pPair {N:ℕ}(v:Spinor)(p q:Color N):Fock N:=pc v p (pc v q 1)
lemma pPair_read {N:ℕ}(u v:Spinor)(p q a b:Color N):
 pr u q (pr u p (pPair v a b))=(deltaSpin u v p a*deltaSpin u v q b-deltaSpin u v p b*deltaSpin u v q a) • (1:Fock N):=by
 unfold pPair
 rw [polar_CAR,pOne,pc_smul]
 simp only [map_sub,map_smul,pOne,smul_smul,←sub_smul]

def pTriple {N:ℕ}(v:Spinor)(a b c:Color N):Fock N:=pc v a (pPair v b c)
lemma pFirst {N:ℕ}(u v:Spinor)(p a b c:Color N):
 pr u p (pTriple v a b c)=deltaSpin u v p a • pPair v b c-deltaSpin u v p b • pPair v a c+deltaSpin u v p c • pPair v a b:=by
 unfold pTriple
 rw [polar_CAR]
 unfold pPair
 rw [polar_CAR,pOne,pc_smul,pc_sub,pc_smul,pc_smul]
 abel

def pTripleBra {N:ℕ}(u:Spinor)(p q r:Color N):Fock N→ₗ[ℂ]Fock N:=(pr u r).comp ((pr u q).comp (pr u p))
theorem actual_polarized_triple {N:ℕ}(u v:Spinor)(p q r a b c:Color N):
 pTripleBra u p q r (pTriple v a b c)=(spinPair u v^3*determinant3 p q r a b c) • (1:Fock N):=by
 unfold pTripleBra
 simp only [LinearMap.comp_apply,pFirst,map_add,map_sub,map_smul,pPair_read,smul_smul,←add_smul,←sub_smul]
 apply congrArg (fun z:ℂ=>z • (1:Fock N))
 unfold deltaSpin determinant3
 ring

def polarizedTrace(N:ℕ)(v:Spinor):Fock N:=∑i:Fin N,∑j:Fin N,∑k:Fin N,pTriple v (i,j) (j,k) (k,i)
def polarizedBra(N:ℕ)(u:Spinor):Fock N→ₗ[ℂ]Fock N:=∑i:Fin N,∑j:Fin N,∑k:Fin N,pTripleBra u (i,j) (j,k) (k,i)

/-- Fully polarized original separated free color-state readout;
for v=Pv_spin the spin factor is u†P v_spin. -/
theorem actual_polarized_trace(N:ℕ)(u v:Spinor):
 polarizedBra N u (polarizedTrace N v)=(3*(N:ℂ)*((N:ℂ)^2-1)*spinPair u v^3) • (1:Fock N):=by
 unfold polarizedBra polarizedTrace
 simp only [LinearMap.sum_apply,map_sum,actual_polarized_triple]
 simp_rw [←sum_smul]
 apply congrArg (fun z:ℂ=>z • (1:Fock N))
 simp_rw [←mul_sum]
 have H:=true_unit_entry_cubic_norm N
 rw [actual_trace_cube_Wick] at H
 have H0:=smul_left_injective ℂ (one_ne_zero:(1:Fock N)≠0) H
 have S:(∑i:Fin N,∑j:Fin N,∑k:Fin N,∑a:Fin N,∑b:Fin N,∑c:Fin N,
      determinant3 (a,b) (b,c) (c,a) (i,j) (j,k) (k,i))=3*(N:ℂ)*((N:ℂ)^2-1):=by
   rw [←H0]
   apply sum_congr rfl;intro i _
   apply sum_congr rfl;intro j _
   apply sum_congr rfl;intro k _
   apply sum_congr rfl;intro a _
   apply sum_congr rfl;intro b _
   apply sum_congr rfl;intro c _
   exact determinant_symmetric _ _ _ _ _ _
 rw [S];ring

theorem actual_all_spin_position(N:ℕ)(u v:Spinor)(x:Fin 4→ℝ):
 polarizedBra N u (polarizedTrace N (mix (propagator x) v))=
 (3*(N:ℂ)*((N:ℂ)^2-1)*spinPair u (mix (propagator x) v)^3) • (1:Fock N):=
 actual_polarized_trace N u (mix (propagator x) v)

#print axioms actual_all_spin_position
#print axioms polar_CAR
#print axioms actual_polarized_trace
end AdS5CFT4.Protected.FermionTrace
