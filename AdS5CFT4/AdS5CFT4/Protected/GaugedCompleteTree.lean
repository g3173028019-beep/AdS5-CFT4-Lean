import AdS5CFT4.Protected.GaugedBulkQuartic
/-! # Leading connected four-point stress-multiplet tensor from the specified 5d gauged action
The true local six-pair vertex and the three meromorphically continued
exchange channels give the reduced (8/c) supergravity seed acted upon by
the actual Ward difference operator. The single Newton coefficient can
be read from independent D3 five-form flux. The non-linear consistent
truncation from the entire ten-dimensional theory is an input, not a
consequence of matching. The result is not an all-loop finite-N identity. -/
noncomputable section
namespace AdS5CFT4.Protected.GaugedScalar.Tree
open BigOperators Real Filter MeasureTheory
open StressWick Witten Witten.Contact.Four Witten.Contact.Four.Mellin Witten.BFExchange Witten.Graviton
open MultipletCross MultipletWard Coupling Quartic
def normalizedLocal (K:ℝ) (a b c d:Y) (uv:Pair):ℂ:=
  ((sourceFour K:ℂ)/(pol a b*pol c d)^2)*Quartic.shape a b c d uv
theorem quartic_contact {n:ℕ} (hn:0<n) {L G:ℝ} (hl:0<L) (hg:0<G)
    (N:newton L G=n/(8*π^2)) (b:Strip) (hd:b.d=2)
    (a c e f:Y) (nz:pol a c*pol e f≠0):
    (∫ uv,(weight b.s b.t uv:ℂ)*normalizedLocal (newton L G) a c e f uv ∂pairs)=
      localTerm (b.s:ℂ) b.t b.k (sigma a c e f) (tau a c e f)/(n:ℂ)*(gammaW b:ℂ):=by
  let K:=newton L G
  let O:=pol a c*pol e f
  have U:(sourceFour K:ℂ)*((π^2/2:ℝ):ℂ)=4/(n:ℂ):=by
    have H:=congrArg Complex.ofReal (calibrations hn hl hg N).2.2.2
    simpa only [Complex.ofReal_mul,Complex.ofReal_div,Complex.ofReal_natCast,Complex.ofReal_ofNat] using H
  have st:(b.s:ℂ)+b.t+b.k=2:=by exact_mod_cast (show b.s+b.t+b.k=2 by unfold Strip.k;linear_combination hd)
  have A:=action_polynomial a c e f nz b.s b.t b.k st
  have E (uv:Pair):(weight b.s b.t uv:ℂ)*normalizedLocal K a c e f uv=
      (sourceFour K/O^2:ℂ)*((weight b.s b.t uv:ℂ)*Quartic.shape a c e f uv):=by unfold normalizedLocal O;ring
  change (∫ uv,(weight b.s b.t uv:ℂ)*normalizedLocal K a c e f uv ∂pairs)=_
  simp_rw [E];rw [integral_const_mul,original_shape_moment b hd]
  rw [←A];unfold O;simp only [div_eq_mul_inv] at U ⊢
  linear_combination contracted a c e f b.s b.t b.k*((pol a c*pol e f)^2)⁻¹*(gammaW b:ℂ)*U
theorem direct_action {n:ℕ} (hn:0<n) {L G:ℝ} (hl:0<L) (hg:0<G)
    (N:newton L G=n/(8*π^2)) (b:Strip) (hd:b.d=2) (hs:1<b.s)
    (a c e f:Y) (nz:pol a c*pol e f≠0):
    measured (canonical (newton L G)) (newton L G)⁻¹ L G b a c e f=
    channel (b.s:ℂ) b.t b.k 1 (sigma a c e f) (tau a c e f)/(n:ℂ):=by
  obtain ⟨sc,vc,tc,_⟩:=calibrations hn hl hg N
  exact matched_direct hn _ _ _ _ (inv_pos.mpr (newton_pos hl hg)) sc vc tc b hd hs a c e f nz
theorem complete_Ward {n:ℕ} (hn:0<n) {L G:ℝ} (hl:0<L) (hg:0<G)
    (N:newton L G=n/(8*π^2)) (b:Strip) (hd:b.d=2) (s1:b.s≠1) (t1:b.t≠1) (k1:b.k≠1)
    (a c e f:Y) (nz:pol a c*pol e f≠0):
    (∫ uv,(weight b.s b.t uv:ℂ)*normalizedLocal (newton L G) a c e f uv ∂pairs)+
      exchanges (b.s:ℂ) b.t b.k (sigma a c e f) (tau a c e f)/(n:ℂ)*(gammaW b:ℂ)=
      rationalWard (b.s:ℂ) b.t (sigma a c e f) (tau a c e f)/(n:ℂ)*(gammaW b:ℂ):=by
  have st:(b.s:ℂ)+b.t+b.k=2:=by exact_mod_cast (show b.s+b.t+b.k=2 by unfold Strip.k;linear_combination hd)
  have W:=total_from_seed (b.s:ℂ) b.t b.k (sigma a c e f) (tau a c e f) st
    (by exact_mod_cast b.hs.ne') (by exact_mod_cast b.ht.ne') (by exact_mod_cast b.hk.ne')
    (by exact_mod_cast (show b.s+1≠0 by linarith [b.hs]))
    (by exact_mod_cast (show b.t+1≠0 by linarith [b.ht]))
    (by exact_mod_cast (show b.k+1≠0 by linarith [b.hk]))
    (by exact_mod_cast s1) (by exact_mod_cast t1) (by exact_mod_cast k1)
  rw [quartic_contact hn hl hg N b hd a c e f nz,W];ring
theorem planar_inputs {gs α L G10 G r:ℝ} (hg:0<gs) (ha:0<α) (hl:0<L) (ht:0<G10)
    (hG:0<G) (hr:0<r) (N:ℕ) (hN:0<N)
    (flux:AdS5CFT4.Moduli.magneticFiveFlux gs 1 (L^4) r=(2*π)^4*α^2*N)
    (iib:16*π*G10=(2*π)^7*gs^2*α^4) (red:AdS5CFT4.Moduli.EHZeroModeMatches L G10 G):
    ∀ (b:Strip) (_:b.d=2) (_:b.s≠1) (_:b.t≠1) (_:b.k≠1) (a c e f:Y) (_:pol a c*pol e f≠0),
    (∫ uv,(weight b.s b.t uv:ℂ)*normalizedLocal (newton L G) a c e f uv ∂pairs)+
      exchanges (b.s:ℂ) b.t b.k (sigma a c e f) (tau a c e f)/(N:ℂ)^2*(gammaW b:ℂ)=
      rationalWard (b.s:ℂ) b.t (sigma a c e f) (tau a c e f)/(N:ℂ)^2*(gammaW b:ℂ):=by
  have R:newton L G=(↑(N^2):ℝ)/(8*π^2):=by rw [Nat.cast_pow];exact from_D3 hg ha hl ht hG hr N flux iib red
  intro b hd hs ht' hk a c e f nz
  simpa only [Nat.cast_pow] using complete_Ward (n:=N^2) (by positivity) hl hG R b hd hs ht' hk a c e f nz
end AdS5CFT4.Protected.GaugedScalar.Tree
#print axioms AdS5CFT4.Protected.GaugedScalar.Tree.direct_action
#print axioms AdS5CFT4.Protected.GaugedScalar.Tree.planar_inputs
