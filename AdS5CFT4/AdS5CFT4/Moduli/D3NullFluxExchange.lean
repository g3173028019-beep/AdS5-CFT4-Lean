import AdS5CFT4.Moduli.D3NullFluxSource
noncomputable section
namespace AdS5CFT4.Moduli.NullFluxExchange
open Matrix Real Polynomial Finset
open AdS5CFT4.Moduli.D3BornInfeld (Vec dot cross matrix radicand scale actual_DBI_det)
open scoped Matrix BigOperators
/-- Actual all-direction Maxwell stress pairing; vacuum×excess
trace contraction zero because each Maxwell stress is traceless. -/
def pair(e b f c:Vec):ℝ:=∑i:Fin 4,∑j:Fin 4,sig i*sig j*stress e b i j*stress f c i j
lemma actual_trace(e b:Vec):(∑i:Fin 4,sig i*stress e b i i)=0:=by norm_num [sig,stress,energy,D3BornInfeld.sq,dot,Fin.sum_univ_four] <;>ring
lemma actual_pair(e b f c:Vec):pair e b f c=(dot b c-dot e f)^2+(dot e c+dot f b)^2:=by
 norm_num [pair,sig,stress,energy,cross,D3BornInfeld.sq,dot,Fin.sum_univ_four] <;>ring
/-- Canonical rank-one generator t=1/√2 gives Fhat=2πα′g F/√2.
This actual tension normalization converts null excess stress to
canonical Maxwell stress. -/
lemma actual_canonical_source {gs α:ℝ}(gp:0<gs)(ap:0<α)(g:ℝ)(h:g^2=4*π*gs):
 AdS5CFT4.Moduli.Probe4.tension3 gs α*(2*π*α)^2*(g^2/2)=1:=by
 unfold AdS5CFT4.Moduli.Probe4.tension3;rw [h];field_simp [gp.ne',ap.ne',pi_ne_zero] <;>ring
/-- Physical weak local W quartic for relative effective field
q(F_L−F_R), q=g/√2: magnetic coefficient q⁴/(16π²m⁴). -/
def weakQuartic(g m:ℝ)(e b f c:Vec):ℝ:=g^4/(64*π^2*m^4)*((D3BornInfeld.sq (b-c)-D3BornInfeld.sq (e-f))^2+4*(dot (e-f) (b-c))^2)
lemma actual_weak(g m:ℝ)(e b f c:Vec)(he:D3BornInfeld.sq e=D3BornInfeld.sq b)(hp:dot e b=0)(hf:D3BornInfeld.sq f=D3BornInfeld.sq c)(hq:dot f c=0):
 weakQuartic g m e b f c=g^4/(16*π^2*m^4)*pair e b f c:=by
 have A:D3BornInfeld.sq (b-c)-D3BornInfeld.sq (e-f)= -2*(dot b c-dot e f):=by unfold D3BornInfeld.sq dot at *;simp [Pi.sub_apply];linear_combination -he+(-hf)
 have B:dot (e-f) (b-c)= -(dot e c+dot f b):=by unfold dot at *;simp [Pi.sub_apply];linear_combination hp+hq
 rw [weakQuartic,A,B,actual_pair];ring
/-- Static exchange Lagrangian of traceless excess stress only;
standard propagator coefficient and measured W mass r=2πα′m.
The interaction energy is its negative in the static source convention. -/
def gravity(gs α r:ℝ)(e b f c:Vec):ℝ:=((2*π)^7*gs^2*α^4/2)*(1/(4*π^3*r^4))*pair e b f c
theorem actual_null_exchange {gs α m:ℝ}(ap:0<α)(mp:0<m)(g:ℝ)(h:g^2=4*π*gs)(e b f c:Vec)
 (he:D3BornInfeld.sq e=D3BornInfeld.sq b)(hp:dot e b=0)(hf:D3BornInfeld.sq f=D3BornInfeld.sq c)(hq:dot f c=0):
 gravity gs α (2*π*α*m) e b f c=weakQuartic g m e b f c:=by
 rw [actual_weak g m e b f c he hp hf hq];unfold gravity
 have H:g^4=(4*π*gs)^2:=by rw [show g^4=(g^2)^2 by ring,h]
 rw [H];field_simp [ap.ne',mp.ne',pi_ne_zero] <;>ring
#print axioms actual_pair
#print axioms actual_canonical_source
#print axioms actual_null_exchange
end AdS5CFT4.Moduli.NullFluxExchange
