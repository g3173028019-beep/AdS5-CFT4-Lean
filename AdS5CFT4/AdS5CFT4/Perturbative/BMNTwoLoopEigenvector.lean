import AdS5CFT4.Perturbative.BMNTwoLoopTraceMap
import AdS5CFT4.Perturbative.BMNTwoLoopCosine
import AdS5CFT4.Perturbative.FirstOrderMixing

/-! # Finite-J two-loop anomalous dimension as a physical trace eigenpair

The measured contact shift is not just a Rayleigh expectation. A correction
to the actual cyclic eigenoperator exists in its finite-dimensional color
trace space, and the complete order-g² eigen-equation for D/(gYM convention)
holds. The residual of the truncated matrix is exactly quadratic in the
expansion parameter. No finite-coupling exact eigenvector is implied. -/
noncomputable section
namespace AdS5CFT4.Perturbative.BMN.TwoLoop
open Module Finset
open scoped BigOperators
set_option linter.unusedSimpArgs false
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem pair_sym (J : ℕ) (f g : ℕ→ℂ) : pair J f g=pair J g f:=by unfold pair;apply Finset.sum_congr rfl;intro r _;ring

theorem pair_path (J : ℕ) (f : ℕ→ℂ) {z : ℂ} (Z : z≠0) (P : z^(J+1)=1) :
    pair J f (pathH J (modeF z))=energy z*pair J f (modeF z) :=by
  unfold pair;rw [Finset.mul_sum];apply Finset.sum_congr rfl;intro r hr
  rw [show pathH J (modeF z) r=energy z*modeF z r from path_wave J r (by have:=Finset.mem_range.mp hr;omega) z Z P];ring

theorem pair_off (J : ℕ) (i j : Gap J) (neq : j≠i) :
    pair J (modeF (momentum J j)) (modeF (momentum J i))=0 :=by
  let f:=modeF (momentum J j)
  let g:=modeF (momentum J i)
  have E:=path_transpose J f g
  change pair J f (pathH J g)=pair J g (pathH J f) at E
  have A : pair J f (pathH J g)=energy (momentum J i)*pair J f g:=pair_path J f (z:=momentum J i) (Complex.exp_ne_zero _) (momentum_period J i)
  have B : pair J g (pathH J f)=energy (momentum J j)*pair J g f:=pair_path J g (z:=momentum J j) (Complex.exp_ne_zero _) (momentum_period J j)
  rw [A,B,pair_sym J g f] at E
  have n : energy (momentum J i)≠energy (momentum J j) :=by
    rw [energy_momentum,energy_momentum]
    exact fun h=>neq ((distinct_energies J) h).symm
  exact (mul_eq_zero.mp (show (energy (momentum J i)-energy (momentum J j))*pair J f g=0 by linear_combination E)).resolve_left (sub_ne_zero.mpr n)

theorem packets (c : ThreeColors ι) (J : ℕ) (m : Gap J) (f : ℕ→ℂ) (S : Sym J f) :
    readGap c J f (eigenTrace J m)=pair J (modeF (momentum J m)) f ∧
    readGap c J f (trueD4 c J (eigenTrace J m))=pair J (modeF (momentum J m)) (twoRow J f) :=by
  have H (r : Fin (J+1)) : ∀hr,readGap c J f (traceVector J r hr)=f r ∧
      readGap c J f (trueD4 c J (traceVector J r hr))=twoRow J f r :=by
    intro hr;rw [←entry_in J r hr];exact ⟨(act_and_read c hr S).2,measured_row c hr S⟩
  have h (r : Fin (J+1)) : (r:ℕ)≤J:=by have:=r.isLt;omega
  constructor
  · simp only [eigenTrace,map_sum,map_smul,smul_eq_mul,fun r=>(H r (h r)).1]
    exact Fin.sum_univ_eq_sum_range (fun r : ℕ=>modeF (momentum J m) r*f r) (J+1)
  · simp only [eigenTrace,map_sum,map_smul,smul_eq_mul,fun r=>(H r (h r)).2]
    exact Fin.sum_univ_eq_sum_range (fun r : ℕ=>modeF (momentum J m) r*twoRow J f r) (J+1)

def leadingH (c : ThreeColors ι) (J : ℕ) :=(2:ℂ) • truePlanarH c J

theorem finite_eigenpair (c : ThreeColors ι) {J : ℕ} (long : 3≤J) (m : Gap J) (M : 0<(m:ℕ)) :
    ∃v : traceSpace (ι:=ι) J,
      (completeEigenbasis c J).equivFun v m=0 ∧
      trueD4 c J (eigenTrace J m)+leadingH c J v=
        (shift J m:ℂ) • eigenTrace J m+(2*eigenE J m) • v ∧
      ∀g : ℂ,leadingH c J (eigenTrace J m+g • v)+g • trueD4 c J (eigenTrace J m+g • v)-
       (2*eigenE J m+g*(shift J m:ℂ)) • (eigenTrace J m+g • v)=g^2 • (trueD4 c J v-(shift J m:ℂ) • v) :=by
  let b:=completeEigenbasis c J
  let f:=modeF (momentum J m)
  let l:=readGap c J f
  have S : Sym J f:=fun _ h=>reflected (Complex.exp_ne_zero _) (momentum_period J m) h
  have B (j : Gap J) : b j=eigenTrace J j :=by
    apply Subtype.ext;exact (completeEigenbasis_apply c J j).trans (eigenTrace_coe J j).symm
  have D (j : Gap J) : leadingH c J (b j)=(2*eigenE J j) • b j:=by
    rw [B,leadingH,LinearMap.smul_apply,(eigenTrace_eigen c J j).apply_eq_smul,smul_smul]
  have inj : Function.Injective (fun j : Gap J=>(2:ℂ)*eigenE J j):=by
    intro i j e;exact distinct_energies J ((mul_left_cancel₀ (by norm_num : (2:ℂ)≠0)) e)
  have half : 2*(m:ℕ)<J+1:=by have:=m.isLt;change (m:ℕ)<J/2+1 at this;omega
  have val:=packets c J m f S
  have N : l (b m)≠0:=by
    change readGap c J f (b m)≠0
    rw [B,val.1]
    change pair J (modeF (momentum J m)) (modeF (momentum J m))≠0
    rw [cosine_norm (z:=momentum J m) (Complex.exp_ne_zero _) (momentum_period J m) (nondegenerate M half)]
    simp [momentum]
    exact_mod_cast Nat.succ_ne_zero J
  have off (j : Gap J) (ne : j≠m) : l (b j)=0:=by rw [B];exact (packets c J j f S).1.trans (pair_off J m j ne)
  have cor:=build_correction b (leadingH c J) (trueD4 c J) (fun j=>2*eigenE J j) m D inj l N off
  have mu : l (trueD4 c J (b m))/l (b m)=(shift J m:ℂ):=by
    change readGap c J f (trueD4 c J (b m))/readGap c J f (b m)=_
    rw [B,val.1,val.2];exact normalized_shift long M half
  dsimp only at cor
  rw [mu,B m] at cor
  exact cor

end AdS5CFT4.Perturbative.BMN.TwoLoop
#print axioms AdS5CFT4.Perturbative.BMN.TwoLoop.finite_eigenpair
