import AdS5CFT4.Perturbative.BMNCutLists
import AdS5CFT4.Perturbative.BMNTopology
import AdS5CFT4.Perturbative.BMNTraceSpectrum

/-! # The actual planar two-loop SU(2) vertex on every two-impurity trace

Physics input (Beisert–Kristjansen–Staudacher): in g²=λ/(16π²) normalization
D−D₀=g² 2Σ(1−Pᵢ,ᵢ₊₁)+g⁴(2Σ(1−Pᵢ,ᵢ₊₂)−8Σ(1−Pᵢ,ᵢ₊₁))+… on the long cyclic sector.
We do not extract this input from a two-loop renormalized path integral. Enumerate
each unlike range-two bond by its X endpoint and its two cyclic orientations.
If one impurity is jumped over, the two cyclic color traces coincide; if it
is exactly targeted, the exchange is zero. Both boundary terms are derived. -/
noncomputable section
namespace AdS5CFT4.Perturbative.BMN.TwoLoop
open Finset
open scoped BigOperators
set_option linter.unusedSimpArgs false
variable {A : Type*} [AddCommGroup A]
def Cyclic (R : Word→A) :=∀u v,R (u++v)=R (v++u)
def row (R : Word→A) (r s : ℕ) :=R (twoWord r s)
def rev (R : Word→A) (w : Word) :=R w.reverse

theorem reverseCyc {R : Word→A} (C : Cyclic R) : Cyclic (rev R) :=by intro u v;simp only [rev,List.reverse_append];exact C ..
theorem row_sym {R : Word→A} (C : Cyclic R) (r s : ℕ) : row R r s=row R s r:=C ..
theorem wrap {R : Word→A} (C : Cyclic R) (a r s : ℕ) :
    R (zs a++twoWord r s)=row R r (s+a) :=by
  rw [C];simp [row,twoWord,List.append_assoc,zs_append]
theorem zero_reverse (r : ℕ) : (zs r).reverse=zs r:=by simp [zs]
theorem reversed_row {R : Word→A} (C : Cyclic R) (r s : ℕ) : row (rev R) r s=row R r s :=by
  change R (twoWord r s).reverse=_
  have e : (twoWord r s).reverse=zs s++twoWord r 0:=by simp [twoWord,zero_reverse,List.append_assoc]
  rw [e,wrap C];simp

/-- With the X endpoint rotated to the root, the middle slot may be X or Z.
The other endpoint is the *actual* second neighbor, not a separation ansatz. -/
def forward (R : Word→A) : Word→A
  | m::true::w =>R (false::m::true::w)-R (true::m::false::w)
  | _ =>0
def reverseMove (R : Word→A) (w : Word) :=forward (rev R) w.reverse
def both (R : Word→A) (w : Word) :=forward R w+reverseMove R w
def rangeTwo (R : Word→A) (w : Word) :=cutSum false w (fun a b=>both R (b++a))
def step2 (R : Word→A) (r s : ℕ) :=if 2≤r then row R r s-row R (r-2) (s+2) else 0

theorem forward_row {R : Word→A} (C : Cyclic R) (r s : ℕ) :
    forward R (zs r++false::zs s)=step2 R r s :=by
  rcases r with _|(_|r)
  · cases s with
    | zero => rfl
    | succ s =>
      change R (twoWord 0 (s+1))-R (zs 1++twoWord 0 s)=0
      rw [wrap C];exact sub_self _
  · rfl
  · change R (twoWord (r+2) s)-R (zs 2++twoWord r s)=_
    rw [wrap C];simp [step2,row]

theorem reversed_rest (r s : ℕ) : (zs r++false::zs s).reverse=zs s++false::zs r :=by
  simp [zero_reverse,List.append_assoc]
theorem both_row {R : Word→A} (C : Cyclic R) (r s : ℕ) :
    both R (zs r++false::zs s)=step2 R r s+step2 R s r :=by
  simp only [both,reverseMove,reversed_rest,forward_row C,forward_row (reverseCyc C),step2,reversed_row C]

theorem two_roots (F : Word→A) (r s : ℕ) :
    cutSum false (twoWord r s) (fun a b=>F (b++a))=F (zs r++false::zs s)+F (zs s++false::zs r) :=by
  rw [twoWord,rooted_pair,cut_cons,cut_cons,cut_z_empty,cut_z_empty]
  simp

theorem range2_row {R : Word→A} (C : Cyclic R) (r s : ℕ) :
    rangeTwo R (twoWord r s)=2 • (step2 R r s+step2 R s r) :=by
  rw [rangeTwo,two_roots,both_row C,both_row C,two_smul];abel

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
def d4 (w : Word) : Pol ι ℂ := 2 • rangeTwo (obs (ι:=ι) (R:=ℂ)) w-8 • planarH w
theorem gauge_range2 (r s : ℕ) :
    (rangeTwo (obs (ι:=ι) (R:=ℂ)) (twoWord r s))=
      2*((if 2≤r then two r s-two (r-2) (s+2) else 0)+(if 2≤s then two r s-two (s-2) (r+2) else 0)) :=by
  rw [range2_row (fun u v=>obs_rotate u v)]
  unfold step2;change 2 • ((if 2≤r then two r s-two (r-2) (s+2) else 0) + (if 2≤s then two s r-two (s-2) (r+2) else 0))=_
  rw [two_flip s r,two_smul,two_mul]

end AdS5CFT4.Perturbative.BMN.TwoLoop
#print axioms AdS5CFT4.Perturbative.BMN.TwoLoop.gauge_range2
