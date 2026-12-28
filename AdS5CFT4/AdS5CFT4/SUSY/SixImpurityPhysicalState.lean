import AdS5CFT4.Perturbative.SixTraceFaithful
import AdS5CFT4.SUSY.SL2FiniteSU
import AdS5CFT4.SUSY.SL2FiniteHermitianGram
/-! Actual embedding of the selected old raw trace words into
the very same SU-projected free Bargmann coordinates used by
the independently verified original BKS D2/D4 operators.
The four-color physical probes imply injectivity of the three
active states in this actual polynomial domain. -/
noncomputable section
namespace AdS5CFT4.SUSY.SixImpurity
open Matrix MvPolynomial
open AdS5CFT4.SUSY.SL2Finite
open AdS5CFT4.Perturbative (Pol obs letter word readAt)

def flavor (f:Bool):Fin 2:=if f then 1 else 0
def suEval (N:ℕ):Pol (Fin N) ℂ→+*Poly 2 N:=
  eval₂Hom C (fun p=>S (N:=N) (flavor p.1) p.2.1 p.2.2)
lemma suEval_C (N:ℕ)(z:ℂ):suEval N (C z)=C z:=by simp [suEval]
lemma suEval_X (N:ℕ)(p:AdS5CFT4.Perturbative.Coord (Fin N)):
    suEval N (X p)=S (N:=N) (flavor p.1) p.2.1 p.2.2:=by simp [suEval]
lemma su_letter (N:ℕ)(f:Bool):
    (letter f:Mat N (Pol (Fin N) ℂ)).map (suEval N)=S (N:=N) (flavor f):=by
  apply Matrix.ext
  intro i j
  exact suEval_X N (f,i,j)
lemma su_singleton (N:ℕ)(hN:0<N)(f:Bool):suEval N (obs [f])=0:=by
  unfold obs
  rw [AddMonoidHom.map_trace]
  simp only [word,Matrix.mul_one,su_letter,S_trace hN]

def actualRead {N:ℕ}(X Z:Mat N ℂ):Poly 2 N→+*ℂ:=
  eval (fun p=>if p.1=0 then X p.2.1 p.2.2 else Z p.2.1 p.2.2)

lemma actualRead_Z {N:ℕ}(X Z:Mat N ℂ)(a:Fin 2):
    (SL2Finite.Z (N:=N) a).map (actualRead X Z)=if a=0 then X else Z:=by
  ext i j
  fin_cases a <;>simp [actualRead,SL2Finite.Z]
lemma actualRead_S {N:ℕ}(X Z:Mat N ℂ)(hx:X.trace=0)(hz:Z.trace=0)(f:Bool):
    (S (N:=N) (flavor f)).map (actualRead X Z)=if f then Z else X:=by
  unfold S
  have H:actualRead X Z (trace (SL2Finite.Z (N:=N) (flavor f)))=0:=by
    rw [AddMonoidHom.map_trace,actualRead_Z]
    cases f <;> simp [flavor,hx,hz]
  ext i j
  have T:=congrArg (fun A:Mat N ℂ=>A i j) (actualRead_Z X Z (flavor f))
  change actualRead X Z (SL2Finite.Z (N:=N) (flavor f) i j-
    (ic 2 N*trace (SL2Finite.Z (N:=N) (flavor f))) • (1:Mat N (Poly 2 N)) i j)=_
  simp only [map_sub,smul_eq_mul,map_mul,H,mul_zero,zero_mul,sub_zero]
  cases f <;>simpa [flavor] using T
lemma read_comp_su {N:ℕ}(X Z:Mat N ℂ)(hx:X.trace=0)(hz:Z.trace=0):
    (actualRead X Z).comp (suEval N)=readAt X Z:=by
  apply MvPolynomial.ringHom_ext
  · intro c
    simp [suEval,actualRead,readAt]
  · rintro ⟨f,i,j⟩
    have H:=congrArg (fun A:Mat N ℂ=>A i j) (actualRead_S X Z hx hz f)
    simp only [Matrix.map_apply] at H
    simp only [RingHom.comp_apply,suEval_X,readAt,eval_X]
    cases f <;>simpa using H

def actualState (N:ℕ)(v:Fin 3→ℂ):Poly 2 N:=
  suEval N (AdS5CFT4.Perturbative.SixMix.state v)
theorem physical_state_nonzero {N:ℕ}(h:4≤N)(v:Fin 3→ℂ)(V:v≠0):actualState N v≠0:=by
  intro T
  apply V
  let i:Fin N:=⟨0,by omega⟩
  let j:Fin N:=⟨1,by omega⟩
  let k:Fin N:=⟨2,by omega⟩
  let l:Fin N:=⟨3,by omega⟩
  have ij:i≠j:=by intro E;have :=congrArg Fin.val E;simp [i,j] at this
  have ik:i≠k:=by intro E;have :=congrArg Fin.val E;simp [i,k] at this
  have il:i≠l:=by intro E;have :=congrArg Fin.val E;simp [i,l] at this
  have jk:j≠k:=by intro E;have :=congrArg Fin.val E;simp [j,k] at this
  have jl:j≠l:=by intro E;have :=congrArg Fin.val E;simp [j,l] at this
  have kl:k≠l:=by intro E;have :=congrArg Fin.val E;simp [k,l] at this
  apply AdS5CFT4.Perturbative.SixMix.all_four_separated i j k l ij ik il jk jl kl v
  intro X Z hx hz
  have E:=congrArg (actualRead X Z) T
  change ((actualRead X Z).comp (suEval N)) (AdS5CFT4.Perturbative.SixMix.state v)=0 at E
  rwa [read_comp_su X Z hx hz] at E

open AdS5CFT4.Protected.Gaussian (inner)
theorem measured_state_nonzero {N:ℕ}(h:4≤N)(v:Fin 3→ℂ)(V:v≠0):
    inner (actualState N v) (actualState N v)≠0:=by
  intro H
  exact physical_state_nonzero h v V ((AdS5CFT4.Protected.Gaussian.inner_self_zero_iff _).mp H)

#print axioms read_comp_su
#print axioms physical_state_nonzero
#print axioms measured_state_nonzero
end AdS5CFT4.SUSY.SixImpurity
