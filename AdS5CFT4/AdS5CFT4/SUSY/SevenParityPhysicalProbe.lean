import AdS5CFT4.SUSY.SevenParityColumn
import AdS5CFT4.SUSY.SixImpurityPhysicalState

/-! # Genuine finite-color measurement of the three active parity states

Embed the actual three-color cyclic shift and fourth compensating
diagonal in arbitrary N≥4 using matrix units. The three selected
traceless matrix measurements separate all three operator
coefficients; hence the finite-N parity obstruction is not an
artifact of a trace-null coordinate vector.
-/
noncomputable section
namespace AdS5CFT4.SUSY.SevenParity
open AdS5CFT4.Perturbative Matrix MvPolynomial
open AdS5CFT4.SUSY.SL2Finite (Poly)

variable {ι:Type*}[Fintype ι][DecidableEq ι]
def orbit (i j k:ι)(a b c:ℂ):Matrix ι ι ℂ :=
  Matrix.single i j a+Matrix.single j k b+Matrix.single k i c

def shift (i j k:ι):Matrix ι ι ℂ := orbit i j k 1 1 1
def diag (i j k l:ι)(a b c:ℂ):Matrix ι ι ℂ :=
  Matrix.single i i a+Matrix.single j j b+Matrix.single k k c-
    Matrix.single l l (a+b+c)

variable (i j k l:ι)
variable (ij:i≠j)(ik:i≠k)(il:i≠l)(jk:j≠k)(jl:j≠l)(kl:k≠l)

include ij ik jk in
lemma shift_trace : (shift i j k).trace=0 := by simp [shift,orbit,ij,jk,ik.symm]
lemma diag_trace (a b c:ℂ):(diag i j k l a b c).trace=0 := by simp [diag]

include ij ik il jk jl kl in
lemma orbit_power (a b c:ℂ)(r:ℕ) :
    shift i j k*(diag i j k l a b c)^r=orbit i j k (b^r) (c^r) (a^r) := by
  induction r with
  | zero=>simp [shift]
  | succ r ih=>
    rw [pow_succ,←Matrix.mul_assoc,ih]
    simp [orbit,diag,mul_add,mul_sub,add_mul,sub_mul,ij,ij.symm,ik,ik.symm,
      il,jk,jk.symm,jl,kl,pow_succ,add_assoc]
    ac_rfl
    
include ij ik jk in
lemma orbit_three (a b c A B C u v w:ℂ) :
    (orbit i j k a b c*orbit i j k A B C*orbit i j k u v w).trace=a*B*w+b*C*u+c*A*v := by
  simp [orbit,mul_add,add_mul,ij,ij.symm,ik,ik.symm,jk,jk.symm]
  ring

def gapWord (r s t:ℕ):Word :=
  (false::BMN.zs r)++((false::BMN.zs s)++(false::BMN.zs t))

include ij ik il jk jl kl in
lemma probe_gap (a b c:ℂ)(r s t:ℕ) :
    readAt (shift i j k) (diag i j k l a b c) (obs (gapWord r s t)) =
      b^r*c^s*a^t+c^r*a^s*b^t+a^r*b^s*c^t := by
  rw [obs_at,gapWord,BMN.value_append,BMN.value_append]
  simp only [valueWord,Bool.false_eq_true,ite_false,BMN.value_zs,orbit_power i j k l ij ik il jk jl kl]
  rw [←Matrix.mul_assoc,orbit_three i j k ij ik jk]

include ij ik il jk jl kl in
lemma probeXZ (a b c:ℂ) :
    readAt (shift i j k) (diag i j k l a b c) (obs wXZ)=0 := by
  rw [obs_at]
  change (shift i j k*(diag i j k l a b c*1)).trace=0
  rw [mul_one,←pow_one (diag i j k l a b c),orbit_power i j k l ij ik il jk jl kl]
  simp [orbit,ij,jk,ik.symm]

include ij ik il jk jl kl in
lemma probeZZ (a b c:ℂ) :
    readAt (shift i j k) (diag i j k l a b c) (obs wZZ)=a^2+b^2+c^2+(a+b+c)^2 := by
  rw [obs_at]
  change (diag i j k l a b c*(diag i j k l a b c*1)).trace=_
  simp [diag,mul_add,mul_sub,add_mul,sub_mul,ij,ij.symm,ik,ik.symm,il,il.symm,
    jk,jk.symm,jl,jl.symm,kl,kl.symm,pow_two] <;> ring

include ij ik il jk jl kl in
lemma probe_even_odd (a b c:ℂ) :
    readAt (shift i j k) (diag i j k l a b c) (even:Pol ι ℂ) =
      2*(b^4+c^4+a^4)-3*(c^3*a+b^3*c+a^3*b)-3*(c*a^3+a*b^3+b*c^3)+
        2*(c^2*a^2+a^2*b^2+b^2*c^2)+2*(b*c*a^2+c*a*b^2+a*b*c^2) ∧
    readAt (shift i j k) (diag i j k l a b c) (odd:Pol ι ℂ) =
      (c^3*a+b^3*c+a^3*b)-(c*a^3+a*b^3+b*c^3) := by
  have Ha : a7=gapWord 0 0 4:=rfl
  have Hb : b7=gapWord 0 3 1:=rfl
  have Hc : c7=gapWord 0 1 3:=rfl
  have Hd : d7=gapWord 0 2 2:=rfl
  have He : e7=gapWord 1 1 2:=rfl
  simp only [even,odd,map_add,map_sub,map_mul,map_ofNat,Ha,Hb,Hc,Hd,He,probe_gap i j k l ij ik il jk jl kl]
  constructor <;> ring

include ij ik il jk jl kl in
lemma probe_double (a b c:ℂ) :
    readAt (shift i j k) (diag i j k l a b c) (double:Pol ι ℂ) =
      (a^2+b^2+c^2-a*b-b*c-c*a)*(a^2+b^2+c^2+(a+b+c)^2) := by
  have Ha:wA=gapWord 0 0 2:=rfl
  have Hb:wB=gapWord 0 1 1:=rfl
  simp only [double,map_mul,map_sub,probeXZ i j k l ij ik il jk jl kl,mul_zero,sub_zero,
    probeZZ i j k l ij ik il jk jl kl,Ha,Hb,probe_gap i j k l ij ik il jk jl kl]
  ring

def rawState (v:Fin 3→ℂ):Pol ι ℂ :=
  C (v 0)*odd+C (v 1)*even+C (v 2)*double

include ij ik il jk jl kl in
lemma actual_separation (v:Fin 3→ℂ)
    (H:∀ X Z:Matrix ι ι ℂ,X.trace=0→Z.trace=0→ readAt X Z (rawState v)=0) :
    v=0 := by
  have T(a b c:ℂ):readAt (shift i j k) (diag i j k l a b c) (rawState v)=0:=
    H _ _ (shift_trace i j k ij ik jk) (diag_trace i j k l a b c)
  have K(a b c:ℂ):=probe_even_odd i j k l ij ik il jk jl kl a b c
  have V(a b c:ℂ):=probe_double i j k l ij ik il jk jl kl a b c
  have A:=T 1 2 4
  have B:=T 4 2 1
  have D:=T 1 0 2
  have RC (X Z:Matrix ι ι ℂ)(a:ℂ):readAt X Z (C a)=a:=by simp [readAt]
  simp only [rawState,map_add,map_mul,RC] at A B D
  rw [(K 1 2 4).1,(K 1 2 4).2,V 1 2 4] at A
  rw [(K 4 2 1).1,(K 4 2 1).2,V 4 2 1] at B
  rw [(K 1 0 2).1,(K 1 0 2).2,V 1 0 2] at D
  norm_num at A B D
  have A0:v 0=0 := by linear_combination (B-A)/84
  have A1:v 1=0 := by linear_combination (42*(A+B)- (980*D)+5880*A0)/(-2352)
  have A2:v 2=0 := by linear_combination (A+42*A0-112*A1)/490
  funext n
  fin_cases n <;>simp [A0,A1,A2]

def state (N:ℕ)(v:Fin 3→ℂ):Poly 2 N:=SixImpurity.suEval N (rawState v)

theorem actual_state_injective {N:ℕ}(h:4≤N)(v:Fin 3→ℂ)(H:state N v=0) :
    v=0 := by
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
  apply actual_separation i j k l ij ik il jk jl kl v
  intro X Z hx hz
  have E:=congrArg (SixImpurity.actualRead X Z) H
  change ((SixImpurity.actualRead X Z).comp (SixImpurity.suEval N)) (rawState v)=0 at E
  rwa [SixImpurity.read_comp_su X Z hx hz] at E

open AdS5CFT4.Protected.Gaussian (inner)
theorem measured_nonzero {N:ℕ}(h:4≤N)(v:Fin 3→ℂ)(V:v≠0):
    inner (state N v) (state N v)≠0:=by
  intro E
  exact V (actual_state_injective h v ((AdS5CFT4.Protected.Gaussian.inner_self_zero_iff _).mp E))

#print axioms actual_state_injective
#print axioms measured_nonzero
end AdS5CFT4.SUSY.SevenParity
