import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.LinearAlgebra.Matrix.Trace
/-! Actual finite-regulator thermal OTOC in an energy eigenbasis.
No assumption of large N or factorization is made in the trace. -/
noncomputable section
open BigOperators Matrix Complex
namespace AdS5CFT4.SUSY.OTOC
variable {J:Type*} [Fintype J] [DecidableEq J]

structure TraceData (J:Type*) where
  β:ℝ
  βpos:0<β
  E:J→ℝ
  V:Matrix J J ℂ
  W:Matrix J J ℂ

def y(d:TraceData J)(i:J):ℂ:=Complex.exp (-(d.β:ℂ)*(d.E i:ℂ)/4)
def Y(d:TraceData J):Matrix J J ℂ:=Matrix.diagonal (y d)
def wave(d:TraceData J)(z:ℂ):Matrix J J ℂ:=fun i j=>
  Complex.exp (Complex.I*z*((d.E i-d.E j:ℝ):ℂ))*d.W i j

/-- Actual y V y W(z) matrix entries, with every color/state sum. -/
def block(d:TraceData J)(z:ℂ):Matrix J J ℂ:=fun i j=>
  y d i*(∑k:J,d.V i k*y d k*wave d z k j)

def raw(d:TraceData J)(z:ℂ):ℂ:=Matrix.trace (block d z*block d z)
def part(d:TraceData J):ℝ:=∑i:J,Real.exp (-d.β*d.E i)
def physical(d:TraceData J)(z:ℂ):ℂ:=raw d z/(part d:ℂ)

theorem actual_trace_block(d:TraceData J)(z:ℂ):
    block d z=Y d*d.V*Y d*wave d z:=by
  ext i j
  rw [Matrix.mul_apply]
  simp only [Y,Matrix.mul_diagonal,Matrix.diagonal_mul,block,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k hk
  ring

theorem actual_thermal_trace(d:TraceData J)(z:ℂ):
    raw d z=Matrix.trace (Y d*d.V*Y d*wave d z*(Y d*d.V*Y d*wave d z)):=by
  rw [raw,actual_trace_block]

lemma part_pos [Nonempty J](d:TraceData J):0<part d:=by
  unfold part
  exact Finset.sum_pos (fun _ _=>Real.exp_pos _) Finset.univ_nonempty

lemma y_nonzero(d:TraceData J)(i:J):y d i≠0:=Complex.exp_ne_zero _

theorem actual_analytic(d:TraceData J):Differentiable ℂ (raw d):=by
  unfold raw Matrix.trace Matrix.diag
  simp only [Matrix.mul_apply,block,wave]
  fun_prop

lemma trace_read(A:Matrix J J ℂ):Matrix.trace (A*A)=∑i:J,∑j:J,A i j*A j i:=by
  rfl

#print axioms actual_thermal_trace
#print axioms actual_analytic
end AdS5CFT4.SUSY.OTOC
