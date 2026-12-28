import AdS5CFT4.Moduli.DInstantonDualHodge
/-! Real Euclidean dual RR nine-form formulation of the classical IIB
axiodilaton sector. The normalization of the classical bulk action is
an input; the local Bogomolny reduction is proved from its positive
9-form norm, not assumed from supersymmetry or from a BPS surface term.
The opposite sign of the scalar dual stress is a tensor identity, not
an analytic continuation of the positive definite norm itself. -/
noncomputable section
namespace AdS5CFT4.Moduli.IIB.DualInstanton
open Real Finset
open scoped BigOperators

def kinetic(φ:ℝ)(a:One)(F:Nine):ℝ:= (inner1 a a+exp (-2*φ)*inner9 F F)/2
def bpsSquare(φ:ℝ)(a b:One):One:=fun i=>a i+exp (-φ)*b i

theorem norm1_nonneg(a:One):0 ≤ inner1 a a:=by
  unfold inner1
  exact Finset.sum_nonneg (fun i _=>mul_self_nonneg (a i))
theorem norm1_zero(a:One):inner1 a a=0↔∀i,a i=0:=by
  unfold inner1
  constructor
  · intro h i
    have out: a i*a i≤∑j,a j*a j:=Finset.single_le_sum (fun j _=>mul_self_nonneg (a j)) (mem_univ i)
    rw [h] at out
    nlinarith [sq_nonneg (a i)]
  · intro h
    simp [h]

theorem actual_square_completion(φ:ℝ)(a b:One):
    kinetic φ a (star1 b)=inner1 (bpsSquare φ a b) (bpsSquare φ a b)/2-exp (-φ)*inner1 a b:=by
  rw [kinetic,hodge_isometry]
  have e:exp (-2*φ)=exp (-φ)^2:=by rw [show -2*φ=-φ+-φ by ring,exp_add];ring
  rw [e]
  have h:inner1 (bpsSquare φ a b) (bpsSquare φ a b)=inner1 a a+exp (-φ)^2*inner1 b b+2*exp (-φ)*inner1 a b:=by
    unfold inner1 bpsSquare
    rw [Finset.mul_sum,Finset.mul_sum,←Finset.sum_add_distrib,←Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    ring
  rw [h]
  ring

theorem genuine_BPS_bound(φ:ℝ)(a b:One):
    -exp (-φ)*inner1 a b≤kinetic φ a (star1 b)∧
    (-exp (-φ)*inner1 a b=kinetic φ a (star1 b)↔∀i,a i+exp (-φ)*b i=0):=by
  rw [actual_square_completion]
  have q:=norm1_nonneg (bpsSquare φ a b)
  constructor
  · linarith
  · have h:(-exp (-φ)*inner1 a b=inner1 (bpsSquare φ a b) (bpsSquare φ a b)/2-exp (-φ)*inner1 a b)↔
        inner1 (bpsSquare φ a b) (bpsSquare φ a b)=0:=by constructor <;>intro t<;>linarith
    exact h.trans (norm1_zero _)

def delta(i j:J):ℝ:=if i=j then 1 else 0
/-- Canonical Hilbert stress for the displayed kinetic terms. The actual
normalized interior contraction supplies F_{iK}F_j{}^K / 8!; trace
subtraction below is specifically in D=10, not D=5. -/
def hilbert(φ:ℝ)(a b:One)(i j:J):ℝ:=a i*a j-delta i j*inner1 a a/2+
  exp (-2*φ)*(contraction9 b i j-delta i j*inner9 (star1 b) (star1 b)/2)
def traceReverse(φ:ℝ)(a b:One)(i j:J):ℝ:=
  (hilbert φ a b i j-delta i j*(∑k,hilbert φ a b k k)/8)/2

theorem stress_actual(φ:ℝ)(a b:One)(i j:J):
    hilbert φ a b i j=a i*a j-delta i j*inner1 a a/2+
      exp (-2*φ)*(delta i j*inner1 b b/2-b i*b j):=by
  rw [hilbert,genuine_contraction9,hodge_isometry]
  unfold delta
  split_ifs <;>ring

theorem actual_stress_trace(φ:ℝ)(a b:One):
    (∑i,hilbert φ a b i i)= -4*inner1 a a+4*exp (-2*φ)*inner1 b b:=by
  have h(i:J):hilbert φ a b i i=a i*a i-inner1 a a/2+exp (-2*φ)*(inner1 b b/2-b i*b i):=by
    rw [stress_actual]
    simp [delta]
  simp_rw [h,Finset.sum_add_distrib,Finset.sum_sub_distrib,←Finset.mul_sum,Finset.sum_const]
  norm_num [nsmul_eq_mul,inner1]
  <;>ring

theorem actual_trace_reverse(φ:ℝ)(a b:One)(i j:J):
    traceReverse φ a b i j=(a i*a j-exp (-2*φ)*b i*b j)/2:=by
  rw [traceReverse,stress_actual,actual_stress_trace]
  ring

theorem BPS_gravity_source_zero(φ:ℝ)(a b:One)(bps:∀i,a i+exp (-φ)*b i=0)(i j:J):
    traceReverse φ a b i j=0:=by
  have e:exp (-2*φ)=exp (-φ)^2:=by rw [show -2*φ=-φ+-φ by ring,exp_add];ring
  have b1:exp (-φ)*b i= -a i:=by linarith [bps i]
  have b2:exp (-φ)*b j= -a j:=by linarith [bps j]
  rw [actual_trace_reverse,e,show exp (-φ)^2*b i*b j=(exp (-φ)*b i)*(exp (-φ)*b j) by ring,b1,b2]
  ring
#print axioms actual_square_completion
#print axioms genuine_BPS_bound
#print axioms BPS_gravity_source_zero
end AdS5CFT4.Moduli.IIB.DualInstanton
