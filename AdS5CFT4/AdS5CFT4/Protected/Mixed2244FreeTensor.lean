import AdS5CFT4.Protected.Mixed22ppFreeCoefficients

/-! Complete list of the six allowed full R/position Wick monomials
of free 2244. Each distinct coefficient is measured independently
in its corresponding explicit Gaussian edge realization: disconnected,
ring, maximal crossing and two mixed Hermitian shorts. The two
crossing-reflected structures have the same external operators
and edge-slot relabeling. The reduced Ward expression is taken only
where the appropriate two reference contractions are nonzero.
This is assembly of the free Wick tensor coefficients, not an
interacting superconformal Ward identity or bulk inversion. -/
noncomputable section
namespace AdS5CFT4.Protected.OneBridge
open scoped Classical

structure Edges2244 where
 n12:ℕ
 n13:ℕ
 n14:ℕ
 n23:ℕ
 n24:ℕ
 n34:ℕ

def allowed2244(e:Edges2244):Prop:=
 e.n12+e.n13+e.n14=2 ∧ e.n12+e.n23+e.n24=2 ∧
 e.n13+e.n23+e.n34=4 ∧ e.n14+e.n24+e.n34=4

theorem actual_edge_constraints(e:Edges2244)(h:allowed2244 e):
 e.n23=e.n14 ∧ e.n24=e.n13 ∧ e.n34=e.n12+2 ∧ e.n12+e.n13+e.n14=2:=by
 obtain ⟨h1,h2,h3,h4⟩:=h
 omega

theorem exactly_six_structures(e:Edges2244)(h:allowed2244 e):
 (e.n12,e.n13,e.n14)∈([(2,0,0),(1,1,0),(1,0,1),(0,2,0),(0,0,2),(0,1,1)]:List (ℕ×ℕ×ℕ)):=by
 have H: e.n12+e.n13+e.n14=2:=(actual_edge_constraints e h).2.2.2
 simp;omega

structure WickWeights where
 g12:ℂ
 g13:ℂ
 g14:ℂ
 g23:ℂ
 g24:ℂ
 g34:ℂ

def edgeMonomial(e:Edges2244)(g:WickWeights):ℂ:=
 g.g12^e.n12*g.g13^e.n13*g.g14^e.n14*g.g23^e.n23*g.g24^e.n24*g.g34^e.n34

def fullTensor(A B C:ℂ)(g:WickWeights):ℂ:=
 g.g12^2*g.g34^4+
 A*g.g12*g.g34^3*(g.g13*g.g24+g.g14*g.g23)+
 B*g.g34^2*((g.g13*g.g24)^2+(g.g14*g.g23)^2)+
 C*g.g34^2*g.g13*g.g24*g.g14*g.g23

/-- Each coefficient is the previous original measured Gaussian
graph evaluation, normalized by the actual external two-point
Gram. The base weights are g_ij=(Y_i·Y_j)/x_ij². -/
def measuredFree2244{N:ℕ}(F:P N)(g:WickWeights):ℂ:=
 (disconnected22p F/fullNorm22p F)*g.g12^2*g.g34^4+
 unitRing22p F*g.g12*g.g34^3*(g.g13*g.g24+g.g14*g.g23)+
 crossedUnit F*g.g34^2*((g.g13*g.g24)^2+(g.g14*g.g23)^2)+
 unitDoubleCross22p F*g.g34^2*g.g13*g.g24*g.g14*g.g23

def rawB(N:ℕ):ℂ:=4*(2*(N:ℂ)^2-3)^2/(((N:ℂ)^2-1)*((N:ℂ)^4-6*(N:ℂ)^2+18))

theorem actual_raw_tensor{N:ℕ}(hN:2≤N)(g:WickWeights):
 measuredFree2244 (tTrace N 4) g=fullTensor (8/((N:ℂ)^2-1)) (rawB N) (24/((N:ℂ)^2-1)) g:=by
 unfold measuredFree2244 fullTensor rawB
 rw [unit_disconnected hN _ (tTrace4_ne hN),ring_raw4 hN,crossed_unit_raw hN,doublecross_raw4 hN,one_mul]

theorem actual_spo_tensor{N:ℕ}(hN:4≤N)(g:WickWeights):
 measuredFree2244 (spo4 N) g=fullTensor (8/((N:ℂ)^2-1)) 0 (24/((N:ℂ)^2-1)) g:=by
 unfold measuredFree2244 fullTensor
 rw [unit_disconnected (by omega) _ (nonzero_four hN),ring_spo4 hN,crossed_unit_spo hN,doublecross_spo4 hN,one_mul]

def sigmaU(g:WickWeights):ℂ:=g.g13*g.g24/(g.g12*g.g34)
def tauUV(g:WickWeights):ℂ:=g.g14*g.g23/(g.g12*g.g34)

theorem exact_reduction(A B C:ℂ)(g:WickWeights)(h12:g.g12≠0)(h34:g.g34≠0):
 fullTensor A B C g/(g.g12^2*g.g34^4)=1+A*(sigmaU g+tauUV g)+B*((sigmaU g)^2+(tauUV g)^2)+C*sigmaU g*tauUV g:=by
 unfold fullTensor sigmaU tauUV
 field_simp [h12,h34] <;>ring

theorem actual_spo_Ward_free{N:ℕ}(hN:4≤N)(g:WickWeights)(h12:g.g12≠0)(h34:g.g34≠0):
 measuredFree2244 (spo4 N) g/(g.g12^2*g.g34^4)=
 1+(8/((N:ℂ)^2-1))*(sigmaU g+tauUV g)+(24/((N:ℂ)^2-1))*sigmaU g*tauUV g:=by
 rw [actual_spo_tensor hN,exact_reduction _ _ _ g h12 h34];ring
theorem actual_raw_Ward_free{N:ℕ}(hN:2≤N)(g:WickWeights)(h12:g.g12≠0)(h34:g.g34≠0):
 measuredFree2244 (tTrace N 4) g/(g.g12^2*g.g34^4)=
 1+(8/((N:ℂ)^2-1))*(sigmaU g+tauUV g)+rawB N*((sigmaU g)^2+(tauUV g)^2)+
 (24/((N:ℂ)^2-1))*sigmaU g*tauUV g:=by
 rw [actual_raw_tensor hN,exact_reduction _ _ _ g h12 h34]

/-- Exchange the two identical long legs. The full R monomials
are invariant without dividing by any zero polarization. -/
def swapLong(g:WickWeights):WickWeights:=⟨g.g12,g.g14,g.g13,g.g24,g.g23,g.g34⟩
theorem long_crossing(A B C:ℂ)(g:WickWeights):fullTensor A B C (swapLong g)=fullTensor A B C g:=by
 unfold fullTensor swapLong;ring

#print axioms exactly_six_structures
#print axioms actual_raw_tensor
#print axioms actual_spo_tensor
#print axioms actual_spo_Ward_free
end AdS5CFT4.Protected.OneBridge
