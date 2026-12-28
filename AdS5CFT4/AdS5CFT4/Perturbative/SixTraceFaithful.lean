import AdS5CFT4.Perturbative.SixTraceRank
import AdS5CFT4.Perturbative.BMNTraceSpace

/-! # Finite-rank separation and the actual three nonzero eigenstates for N≥4

Three simple traceless finite matrix probes separate U,V,W at any ≥4 distinct
colors. Hence each actual cubic root has a nonzero physical eigenpolynomial.
At N=3 two probes separate U,V; the trace identity reduces rank to two.
At N=2 the remaining physical state was witnessed by Pauli matrices. -/
noncomputable section
namespace AdS5CFT4.Perturbative.SixMix
open Matrix BMN
set_option linter.unusedSimpArgs false
variable {ι:Type*} [Fintype ι] [DecidableEq ι]

def fourZ (i j k l:ι) (a b c d:ℂ) : Mat ι ℂ :=
  Matrix.single i i a+Matrix.single j j b+Matrix.single k k c+Matrix.single l l d

theorem fourZ_trace (i j k l:ι) (a b c d:ℂ) : (fourZ i j k l a b c d).trace=a+b+c+d := by simp [fourZ]

theorem fourZ_power (i j k l:ι) (ij:i≠j) (ik:i≠k) (il:i≠l) (jk:j≠k) (jl:j≠l)
    (a b c d:ℂ) (r:ℕ) :
    probeX i j*(fourZ i j k l a b c d)^r=Matrix.single i j (b^r)+Matrix.single j i (a^r) := by
  induction r with
  | zero=>simp [probeX]
  | succ r ih=>
    rw [pow_succ,←Matrix.mul_assoc,ih]
    simp [fourZ,add_mul,mul_add,ij,ij.symm,ik,il,jk,jl,pow_succ,add_comm]

theorem fourZ_trace_sq (i j k l:ι) (ij:i≠j) (ik:i≠k) (il:i≠l) (jk:j≠k) (jl:j≠l) (kl:k≠l)
    (a b c d:ℂ) : ((fourZ i j k l a b c d)^2).trace=a^2+b^2+c^2+d^2 := by
  simp [fourZ,pow_two,add_mul,mul_add,trace_add,ij,ij.symm,ik,ik.symm,il,il.symm,jk,jk.symm,jl,jl.symm,kl,kl.symm]

theorem fourZ_two (i j k l:ι) (ij:i≠j) (ik:i≠k) (il:i≠l) (jk:j≠k) (jl:j≠l)
    (a b c d:ℂ) (r s:ℕ) :
    readAt (probeX i j) (fourZ i j k l a b c d) (two r s)=a^r*b^s+b^r*a^s := by
  rw [eval_two,fourZ_power i j k l ij ik il jk jl,fourZ_power i j k l ij ik il jk jl]
  simp [add_mul,mul_add,ij,ij.symm,mul_comm,add_comm]

theorem eval_Z2 (X Z:Mat ι ℂ) : readAt X Z Z2=(Z^2).trace := by simp [Z2,obs_at,valueWord,pow_two]
theorem eval_state (X Z:Mat ι ℂ) (v:Fin 3 → ℂ) :
    readAt X Z (state v)=v 0*readAt X Z U+v 1*readAt X Z V+v 2*readAt X Z W := by
  simp [state,eval_constant]

/-- Here the separation is performed entirely on actual traceless matrix values,
not on an abstract symbol Gram matrix. -/
theorem all_four_separated (i j k l:ι) (ij:i≠j) (ik:i≠k) (il:i≠l) (jk:j≠k) (jl:j≠l) (kl:k≠l)
    (v:Fin 3 → ℂ) (H:∀ X Z:Mat ι ℂ,X.trace=0 → Z.trace=0 → readAt X Z (state v)=0) : v=0 := by
  have hx:(probeX i j).trace=0:= (probe_traceless i j k ij).1
  have R (a b c d:ℂ) (z:a+b+c+d=0) :=
    H (probeX i j) (fourZ i j k l a b c d) hx ((fourZ_trace i j k l a b c d).trans z)
  have h1:=R 1 0 (-1) 0 (by norm_num)
  have h2:=R 1 (-1) 0 0 (by norm_num)
  have h3:=R 1 0 1 (-2) (by norm_num)
  have p (a b c d:ℂ) (r s:ℕ) :=fourZ_two i j k l ij ik il jk jl a b c d r s
  have q (a b c d:ℂ):=fourZ_trace_sq i j k l ij ik il jk jl kl a b c d
  have A0:(blockFour:Pol ι ℂ)=two 0 2:=rfl
  have B0:(alternatingFour:Pol ι ℂ)=two 1 1:=rfl
  simp only [eval_state,U,V,W,A,B,C,D,E,A0,B0,map_sub,map_mul,eval_Z2,p,q] at h1 h2 h3
  norm_num at h1 h2 h3
  have x:v 0=0:=by linear_combination (3*h1-h3)/2
  have y:v 1=0:=by linear_combination h1-h2/4
  have z:v 2=0:=by linear_combination (h3-h1)/4
  funext a;fin_cases a <;> simp [x,y,z]

theorem actual_nonzero_eigen (i j k l:ι) (ij:i≠j) (ik:i≠k) (il:i≠l) (jk:j≠k) (jl:j≠l) (kl:k≠l)
    (x:ℂ) (h:cubic (Fintype.card ι:ℂ) x=0) :
    ∃ v:Fin 3 → ℂ,
      (∃ X Z:Mat ι ℂ,X.trace=0∧Z.trace=0∧readAt X Z (state v)≠0) ∧
      ∀ X Z:Mat ι ℂ,X.trace=0 → Z.trace=0 → readAt X Z (oneLoop (state v))=x*readAt X Z (state v) := by
  obtain ⟨v,hv,E⟩:=(eigvec_iff (Fintype.card ι:ℂ) x).2 h
  refine ⟨v,?_,?_⟩
  · by_contra H
    push_neg at H
    exact hv (all_four_separated i j k l ij ik il jk jl kl v (by
      intro X Z hX hZ;exact H X Z hX hZ))
  · intro X Z hX hZ
    exact coefficient_eigen_is_physical (readAt X Z) (eval_kills X Z hX hZ) (eval_constant X Z) v x E

theorem rank3_basis_separated (a b:ℂ) (H:∀ X Z:Mat (Fin 3) ℂ,X.trace=0 → Z.trace=0 → 
      a*readAt X Z U+b*readAt X Z V=0) : a=0∧b=0 := by
  let X:Mat (Fin 3) ℂ:=probeX (ι:=Fin 3) 0 1
  let Z:=spectralProbe (ι:=Fin 3) 0 1 2
  have hx:X.trace=0:=by
    dsimp [X]
    exact (probe_traceless (ι:=Fin 3) 0 1 2 (by decide)).1
  have h0:=H X (Z 0) hx (spectralProbe_traceless (ι:=Fin 3) 0 1 2 0)
  have h1:=H X (Z (-1)) hx (spectralProbe_traceless (ι:=Fin 3) 0 1 2 (-1))
  have p (t:ℂ) (r s:ℕ) := spectralProbe_two (ι:=Fin 3) 0 1 2 (by decide) (by decide) (by decide) t r s
  change a*readAt (probeX (ι:=Fin 3) 0 1) (spectralProbe (ι:=Fin 3) 0 1 2 0) U+
    b*readAt (probeX (ι:=Fin 3) 0 1) (spectralProbe (ι:=Fin 3) 0 1 2 0) V=0 at h0
  change a*readAt (probeX (ι:=Fin 3) 0 1) (spectralProbe (ι:=Fin 3) 0 1 2 (-1)) U+
    b*readAt (probeX (ι:=Fin 3) 0 1) (spectralProbe (ι:=Fin 3) 0 1 2 (-1)) V=0 at h1
  simp only [U,V,A,B,C,map_sub,p] at h0 h1
  norm_num at h0 h1
  constructor
  · linear_combination h0
  · linear_combination h0-h1/4

theorem rank3_nonzero_eigen (x:ℂ) :
    ∃ X Z:Mat (Fin 3) ℂ,X.trace=0∧Z.trace=0∧readAt X Z (eigen3 x)≠0 := by
  by_contra H
  push_neg at H
  have Z:=rank3_basis_separated (x-18) (-6) (by
    intro X Z hX hZ
    have R:=H X Z hX hZ
    simp only [eigen3,map_mul,map_sub,eval_constant,map_ofNat] at R
    linear_combination R)
  norm_num at Z

end AdS5CFT4.Perturbative.SixMix
#print axioms AdS5CFT4.Perturbative.SixMix.all_four_separated
#print axioms AdS5CFT4.Perturbative.SixMix.actual_nonzero_eigen
#print axioms AdS5CFT4.Perturbative.SixMix.rank3_nonzero_eigen
