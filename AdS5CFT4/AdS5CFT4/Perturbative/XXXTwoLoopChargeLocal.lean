import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Algebra.Ring.Commute

/-! Beisert–Kristjansen–Staudacher hep-th/0303060 (8.2)–(8.5).
The second-order parity-odd commutator density reduces to a
telescoping difference on the true five-site **binary** spin
configurations. The three-flavor reduction is not assumed.
This is the local identity needed after translating all relative
overlap terms to nonnegative site offsets. -/
noncomputable section
namespace AdS5CFT4.Perturbative.XXX.TwoLoopOdd
open Matrix
open scoped Matrix

def bracket {R:Type*}[Ring R](A B:R):R:=A*B-B*A
def symPair {I R:Type*}[AddMonoidWithOne I][Ring R](P:I→R)(i:I):R:=
    P i*P (i+1)+P (i+1)*P i
def oddPair {I R:Type*}[AddMonoidWithOne I][Ring R](P:I→R)(i:I):R:=
    P (i+1)*P i-P i*P (i+1)
def oddTriple {I R:Type*}[AddMonoidWithOne I][Ring R](P:I→R)(i:I):R:=
    P (i+2)*P (i+1)*P i-P i*P (i+1)*P (i+2)

def localK1 {R:Type*}[Ring R](P:ℕ→R):R:=
    bracket (P 2) (oddPair P 0)+bracket (P 1) (oddPair P 0)+
    bracket (P 0) (oddPair P 0)+bracket (P 0) (oddPair P 1)
def localK2 {R:Type*}[Ring R](P:ℕ→R):R:=
    (bracket (symPair P 2) (oddPair P 0)+bracket (symPair P 1) (oddPair P 0)+
     bracket (symPair P 0) (oddPair P 0)+bracket (symPair P 0) (oddPair P 1)+
     bracket (symPair P 0) (oddPair P 2))+
    2*(bracket (P 3) (oddTriple P 0)+bracket (P 2) (oddTriple P 0)+
       bracket (P 1) (oddTriple P 0)+bracket (P 0) (oddTriple P 0)+
       bracket (P 0) (oddTriple P 1))

abbrev State5:=Fin 5→Bool
abbrev Wave5:=State5→ℂ
abbrev Op5:=Module.End ℂ Wave5

def swap5(k:Fin 4)(x:State5):State5:=x∘Equiv.swap k.castSucc k.succ

def localP(k:ℕ):Op5 where
  toFun f:=fun x=>f (swap5 ⟨k%4,Nat.mod_lt _ (by decide)⟩ x)
  map_add' f g:=rfl
  map_smul' a f:=rfl

theorem swap5_zero(a b c d e:Bool):swap5 0 ![a,b,c,d,e]=![b,a,c,d,e]:=by
  funext i;fin_cases i <;>rfl
theorem swap5_one(a b c d e:Bool):swap5 1 ![a,b,c,d,e]=![a,c,b,d,e]:=by
  funext i;fin_cases i <;>rfl
theorem swap5_two(a b c d e:Bool):swap5 2 ![a,b,c,d,e]=![a,b,d,c,e]:=by
  funext i;fin_cases i <;>rfl
theorem swap5_three(a b c d e:Bool):swap5 3 ![a,b,c,d,e]=![a,b,c,e,d]:=by
  funext i;fin_cases i <;>rfl

theorem actual_local_one:localK1 localP=2*(localP 0-localP 1):=by
  ext f x
  have E:x=![x 0,x 1,x 2,x 3,x 4]:=by funext i;fin_cases i <;>rfl
  rw [E]
  generalize x 0=a, x 1=b,x 2=c,x 3=d,x 4=e
  cases a <;>cases b <;>cases c <;>cases d <;>cases e <;>
    simp [localK1,two_mul,bracket,oddPair,localP,Module.End.mul_apply,LinearMap.add_apply,
      LinearMap.sub_apply,swap5_zero,swap5_one,swap5_two,swap5_three] <;>ring

set_option maxHeartbeats 700000 in
theorem actual_symbolic_two(f:Wave5)(a b c d e:Bool):
    localK2 localP f ![a,b,c,d,e]=
    -2*f ![a,c,d,b,e]-2*f ![a,d,b,c,e]+2*f ![b,c,a,d,e]+2*f ![b,d,c,a,e]
       +2*f ![c,a,b,d,e]-2*f ![c,b,d,a,e]+2*f ![d,a,c,b,e]-2*f ![d,b,a,c,e]:=by
  simp [localK2,two_mul,bracket,symPair,oddPair,oddTriple,localP,Module.End.mul_apply,
      LinearMap.add_apply,LinearMap.sub_apply,swap5_zero,swap5_one,swap5_two,swap5_three]
  ring

theorem actual_local_two:localK2 localP=4*(localP 0-localP 2):=by
  apply LinearMap.ext
  intro f
  funext x
  have E:x=![x 0,x 1,x 2,x 3,x 4]:=by funext i;fin_cases i <;>rfl
  rw [E,actual_symbolic_two]
  simp [show (4:Op5)=2+2 by norm_num,add_mul,two_mul,localP,Module.End.mul_apply,
    LinearMap.add_apply,LinearMap.sub_apply,swap5_zero,swap5_two]
  generalize x 0=a, x 1=b,x 2=c,x 3=d,x 4=e
  cases a <;>cases b <;>cases c <;>cases d <;>cases e <;>ring

#print axioms actual_local_one
#print axioms actual_local_two
end AdS5CFT4.Perturbative.XXX.TwoLoopOdd
