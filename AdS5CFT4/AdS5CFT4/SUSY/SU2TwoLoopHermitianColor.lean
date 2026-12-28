import AdS5CFT4.SUSY.SU2TwoLoopColorProjection
import AdS5CFT4.SUSY.SL2FiniteHermitianVertex
/-! Actual BKS three-derivative color tensor is Hermitian:
all three incoming/outgoing matrix units are interchanged,
with transpose on the literal matrix trace. No planar limit. -/
noncomputable section
open Matrix Finset BigOperators MvPolynomial
namespace AdS5CFT4.SUSY.SU2TwoLoop
open SL2Finite
abbrev Triple (N:ℕ):=Ix N × Ix N × Ix N
def color3 {N:ℕ}(o i:Triple N):ℂ:=
  core (br (E o.1:Mat N ℂ) (E o.2.1)) (E o.2.2) i.1 i.2.1 i.2.2

lemma br_t {N:ℕ}(A B:Mat N ℂ):(br A B).transpose=br B.transpose A.transpose:=by
  unfold br
  rw [Matrix.transpose_sub,Matrix.transpose_mul,Matrix.transpose_mul]
lemma nested_flip {R:Type*}[CommRing R]{N:ℕ}(A B C:Mat N R):
    br C (br B A)=br (br A B) C:=by unfold br;noncomm_ring

theorem color3_sym {N:ℕ}(o i:Triple N):color3 o i=color3 i o:=by
  unfold color3 core
  rw [←Matrix.trace_transpose (br (br (E o.1:Mat N ℂ) (E o.2.1)) (E (d i.2.2)) *
    br (br (E (d i.1)) (E (d i.2.1))) (E o.2.2)),Matrix.transpose_mul]
  simp only [br_t,E_trans,d_d,nested_flip]

lemma br_map {R T:Type*}[CommRing R][CommRing T]{N:ℕ}(f:R→+*T)(A B:Mat N R):
    (br A B).map f=br (A.map f) (B.map f):=by
  unfold br
  rw [Matrix.map_sub,Matrix.map_mul,Matrix.map_mul]
  all_goals first | exact map_add f | exact map_sub f | exact map_mul f | exact map_zero f

theorem color3_real {N:ℕ}(o i:Triple N):(starRingEnd ℂ) (color3 o i)=color3 o i:=by
  unfold color3 core
  rw [AddMonoidHom.map_trace,Matrix.map_mul]
  simp only [br_map,E_conj]
  all_goals first | exact map_add (starRingEnd ℂ) | exact map_sub (starRingEnd ℂ) | exact map_mul (starRingEnd ℂ) | exact map_zero (starRingEnd ℂ)

lemma color3_mapC {K N:ℕ}(o i:Triple N):
    core (br (E o.1:Mat N (Poly K N)) (E o.2.1)) (E o.2.2) i.1 i.2.1 i.2.2=
      C (color3 o i):=by
  unfold core color3
  simp only [E_mapC,←br_map]
  rw [←Matrix.map_mul,←AddMonoidHom.map_trace]
  all_goals first | rfl | exact map_add (C:ℂ→+*Poly K N) | exact map_sub (C:ℂ→+*Poly K N) | exact map_mul (C:ℂ→+*Poly K N) | exact map_zero (C:ℂ→+*Poly K N)

#print axioms color3_sym
#print axioms color3_real
#print axioms color3_mapC
end AdS5CFT4.SUSY.SU2TwoLoop
