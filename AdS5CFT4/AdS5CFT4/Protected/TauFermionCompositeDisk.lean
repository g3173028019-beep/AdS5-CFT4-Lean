import AdS5CFT4.Protected.TauDiskCoordinates
/-! The original triangular-gauge type-IIB composite connection,
Q=-d(Re τ)/(2 Im τ), P=i dτ/(2 Im τ), in the real unit-disk
coordinate. Physical convention: hep-th/0003072v3 §2 (local
U(1) charges), hep-th/9912159v1 eq.(2.1–2.2).
The actual Cayley Jacobian exposes the pure phase gradient and
the independent nonlinear disk connection. -/
noncomputable section
namespace AdS5CFT4.Protected.Tau.Composite
open Complex Real
open scoped ComplexConjugate
open AdS5CFT4.Protected.Tau.Disk

def Q(τ v:ℂ):ℝ:= -(v/(2*(τ.im:ℂ))).re
def P(τ v:ℂ):ℂ:= Complex.I*v/(2*(τ.im:ℂ))
def diskQ(w v:ℂ):ℝ:= -(conj w*v/(1-(normSq w:ℂ))).im
def phaseRate(w v:ℂ):ℝ:=(v/(1-w)).im
def diskP(w v:ℂ):ℂ:= -v/(1-(normSq w:ℂ))
def phaseSquare(w:ℂ):ℂ:=(1-conj w)/(1-w)

lemma genuine_ratio{a b:ℝ}(hb:0<b){w:ℂ}(h:normSq w<1)(v:ℂ):
 (deriv (cayley a b) w*v)/(2*((cayley a b w).im:ℂ))=
 Complex.I*phaseSquare w*v/(1-(normSq w:ℂ)):=by
 rw [(actual_jacobian a b h).deriv,imag_read]
 unfold jac phaseSquare
 push_cast
 have A:1-w≠0:=disk_den h
 have B:1-(normSq w:ℂ)≠0:=by exact_mod_cast (sub_pos.mpr h).ne'
 have D:((normSq (1-w):ℝ):ℂ)=conj (1-w)*(1-w):=normSq_eq_conj_mul_self
 rw [D,map_sub,map_one]
 have C:1-conj w≠0:=by
   intro E
   have F:=congrArg conj E
   apply A;simpa using F
 field_simp [A,B,C,show (b:ℂ)≠0 by exact_mod_cast hb.ne'] <;>ring

lemma ratio_split{w:ℂ}(h:normSq w<1)(v:ℂ):
 phaseSquare w*v/(1-(normSq w:ℂ))=
 v/(1-w)-conj w*v/(1-(normSq w:ℂ)):=by
 have H:((normSq w:ℝ):ℂ)=conj w*w:=normSq_eq_conj_mul_self
 have B:1-(normSq w:ℂ)≠0:=by exact_mod_cast (sub_pos.mpr h).ne'
 unfold phaseSquare
 rw [H] at B ⊢
 field_simp [disk_den h,B] <;>ring

theorem actual_disk_Q{a b:ℝ}(hb:0<b){w:ℂ}(h:normSq w<1)(v:ℂ):
 Q (cayley a b w) (deriv (cayley a b) w*v)=phaseRate w v+diskQ w v:=by
 unfold Q
 rw [genuine_ratio hb h,show Complex.I*phaseSquare w*v/(1-(normSq w:ℂ))=
   Complex.I*(phaseSquare w*v/(1-(normSq w:ℂ))) by ring,ratio_split h]
 simp [phaseRate,diskQ,Complex.mul_re];ring

theorem actual_disk_P{a b:ℝ}(hb:0<b){w:ℂ}(h:normSq w<1)(v:ℂ):
 P (cayley a b w) (deriv (cayley a b) w*v)=phaseSquare w*diskP w v:=by
 unfold P diskP
 rw [show Complex.I*(deriv (cayley a b) w*v)/(2*(((cayley a b w).im:ℝ):ℂ))=
  Complex.I*((deriv (cayley a b) w*v)/(2*((cayley a b w).im:ℂ))) by ring,
  genuine_ratio hb h]
 ring_nf
 rw [Complex.I_sq]
 ring

#print axioms actual_disk_Q
#print axioms actual_disk_P
end AdS5CFT4.Protected.Tau.Composite
