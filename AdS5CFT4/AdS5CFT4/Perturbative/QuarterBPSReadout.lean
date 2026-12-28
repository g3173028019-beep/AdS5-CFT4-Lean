import AdS5CFT4.Perturbative.QuarterBPSGram
import AdS5CFT4.Perturbative.QuarticMixing

/-! # Genuine trace interpretation of the seven Wick diagrams.
A label means the same literal matrix-coordinate trace as in the full D₂,
not an independently postulated abstract seven-state Hilbert space. -/
noncomputable section
namespace AdS5CFT4.Perturbative.Quarter
open Finset Matrix MvPolynomial TwoFlavorWick
open AdS5CFT4.Protected
open AdS4CFT3.M2AllRankTraceGram (edgeWord Coloring)
open AdS4CFT3.M2ActualProtectedTracePolynomialFeatures (EdgeColor)
set_option linter.unusedSimpArgs false

def embed (N : ℕ) : Coord (Fin N) ↪ EdgeColor (N+N) where
  toFun x := painted x.1 x.2
  inj' := by
    rintro ⟨f,e⟩ ⟨g,h⟩ hh
    exact Prod.ext (painted_eq f g e h |>.mp hh).1 (painted_eq f g e h |>.mp hh).2

@[simp] theorem embed_apply (N : ℕ) (f : Bool) (i j : Fin N) :
    embed N (f,i,j)=painted f (i,j) := rfl

def traces (N : ℕ) (a : Fin 7) : Pol (Fin N) ℂ :=
  match a.val with
  | 0 => obs [false,false] * obs [true,true]
  | 1 => obs [false,true] * obs [false,true]
  | 2 => blockFour
  | 3 => alternatingFour
  | 4 => obs [false,false] * obs [true] * obs [true]
  | 5 => obs [true,true] * obs [false] * obs [false]
  | _ => obs [false,true] * obs [false] * obs [true]

def unpack (N : ℕ) : Coloring N 4 ≃ Fin N × Fin N × Fin N × Fin N where
  toFun f := (f 0,f 1,f 2,f 3)
  invFun x := ![x.1,x.2.1,x.2.2.1,x.2.2.2]
  left_inv f := by funext i; fin_cases i <;> rfl
  right_inv x := by rcases x with ⟨a,b,c,d⟩; rfl

def order (a : Fin 7) : Equiv.Perm (Fin 4) :=
  match a.val with
  | 0 => Equiv.swap 0 2 * Equiv.swap 1 3
  | 1 => Equiv.swap 0 1 * Equiv.swap 0 2 * Equiv.swap 2 3
  | 2 => 1
  | 3 => Equiv.swap 1 2
  | 4 => Equiv.swap 0 1 * Equiv.swap 0 2 * Equiv.swap 1 3
  | 5 => 1
  | _ => Equiv.swap 0 2 * Equiv.swap 2 3

def unpackOrder (N : ℕ) (a : Fin 7) : Coloring N 4 ≃ Fin N × Fin N × Fin N × Fin N :=
  (Equiv.arrowCongr (order a) (Equiv.refl (Fin N))).trans (unpack N)

theorem wiring_sum (N : ℕ) (a : Fin 7) :
    basis N a =
      ∑ i : Fin N,∑ j : Fin N,∑ k : Fin N,∑ l : Fin N,
        ∏ v : Fin 4, X (tagged f2 (wiring a) ((![i,j,k,l]) ∘ order a) v) := by
  unfold basis operator
  rw [Fintype.sum_equiv (unpackOrder N a) _ (fun x => ∏ v : Fin 4,
      X (tagged f2 (wiring a) ((unpackOrder N a).symm x) v)) (by intro i;rw [Equiv.symm_apply_apply])]
  simp only [Fintype.sum_prod_type]
  rfl

-- Expand only the actual trace factors, then compare their ordered summands.
-- In particular no tactic tries to normalize entire sums of polynomials.
theorem trace_is_wiring (N : ℕ) (a : Fin 7) :
    rename (embed N) (traces N a)=basis N a := by
  rw [wiring_sum]
  fin_cases a <;>
    dsimp [traces] <;>
    simp only [blockFour,alternatingFour,
      obs,word,Matrix.mul_one,Matrix.trace,Matrix.diag_apply,Matrix.mul_apply,
      letter,map_sum,map_mul,rename_X,embed_apply,Finset.sum_mul,Finset.mul_sum]
  all_goals
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    apply Finset.sum_congr rfl
    intro k _
    apply Finset.sum_congr rfl
    intro l _
    simp [tagged,edgeWord,wiring,Equiv.Perm.mul_apply,Equiv.swap_apply_def,f2,
      Fin.prod_univ_succ,order,Function.comp_apply,Function.Embedding.coeFn_mk]
    try ring

theorem actual_trace_gram (N : ℕ) (a b : Fin 7) :
    Gaussian.inner (traces N a) (traces N b)=gram N a b := by
  rw [←BargmannTransport.gaussian_rename_isometry (embed N),
    trace_is_wiring,trace_is_wiring,basis_gram]

end AdS5CFT4.Perturbative.Quarter
#print axioms AdS5CFT4.Perturbative.Quarter.actual_trace_gram
