import AdS5CFT4.Moduli.D3CoulombDilatonDBI
import AdS5CFT4.SUSY.RankNormalDBI
/-! Selected angular-constant transverse AdS graph displacement of
the magnetic D5, independent of its S5 normal scalar. Background
X=qz and fixed magnetic flux q are calibrated. Use time index 0,
radial z index 1. The physical pullback of external C4 wedged with
the magnetic F gives −q ∂z X in the Euclidean DBI action density
(after continuation of time); no varying angular gauge flux. -/
noncomputable section
namespace AdS5CFT4.SUSY.RankGraphNormal
open Matrix Real Filter
open scoped Topology
open AdS5CFT4.SUSY.RankNormal (c cpos)
open AdS5CFT4.Moduli.CoulombDilaton (Vec minkNorm radialGram)
def jet(q t:ℝ)(p:Vec):Vec:=![t*p 0,q+t*p 1,t*p 2,t*p 3]
lemma jet_norm(q t:ℝ)(p:Vec):
 minkNorm (jet q t p)=q^2+2*q*t*p 1+t^2*minkNorm p:=by
 simp [minkNorm,jet,AdS5CFT4.Moduli.CoulombDilaton.sign,Fin.sum_univ_succ]
 ring
def gram(q z t:ℝ)(p:Vec):Matrix (Fin 4⊕Fin 2) (Fin 4⊕Fin 2) ℝ:=
 fromBlocks ((1/z^2) • radialGram 1 1 (jet q t p)) 0 0 !![1,-q;q,1]
theorem original_det(q t:ℝ)(p:Vec){z:ℝ}(Z:0<z):
 -(gram q z t p).det=(c q)*(c q+2*q*t*p 1+t^2*minkNorm p)/z^8:=by
 have D:=AdS5CFT4.Moduli.CoulombDilaton.original_D3_det (L:=1) (r:=1)
   (by norm_num) (by norm_num) (jet q t p)
 simp at D
 unfold gram
 rw [det_fromBlocks_zero₂₁,det_smul,det_fin_two]
 simp [Fintype.card_fin]
 rw [show (radialGram 1 1 (jet q t p)).det= -(1+minkNorm (jet q t p)) by linarith]
 rw [jet_norm]
 unfold c
 field_simp [Z.ne'] <;>ring
def A(q t:ℝ)(p:Vec):ℝ:=c q+2*q*t*p 1+t^2*minkNorm p
def dbiwz(q t:ℝ)(p:Vec):ℝ:=sqrt (c q)*sqrt (A q t p)-q*(q+t*p 1)
lemma at_zero(q:ℝ)(p:Vec):dbiwz q 0 p=1:=by
 unfold dbiwz A
 simp [←pow_two,sq_sqrt (cpos q).le]
 unfold c
 ring
lemma exact_remainder(q t:ℝ)(p:Vec)(h:0≤A q t p):
 (dbiwz q t p-1)*(sqrt (c q)*sqrt (A q t p)+c q+q*t*p 1)=
 t^2*(c q*minkNorm p-q^2*(p 1)^2):=by
 unfold dbiwz
 have Q:(sqrt (c q)*sqrt (A q t p))^2=c q*A q t p:=by
  rw [mul_pow,sq_sqrt (cpos q).le,sq_sqrt h]
 unfold A at *
 unfold c at *
 linear_combination Q
theorem actual_graph_quadratic(q:ℝ)(p:Vec):
 Tendsto (fun t:ℝ=>(dbiwz q t p-1)/t^2) (𝓝[≠] 0)
    (𝓝 ((minkNorm p-q^2*(p 1)^2/c q)/2)):=by
 let B(t:ℝ):ℝ:=sqrt (c q)*sqrt (A q t p)+c q+q*t*p 1
 have D:ContinuousAt (A q · p) 0:=by unfold A;fun_prop
 have C:ContinuousAt B 0:=by dsimp [B];fun_prop
 have S:B 0=2*c q:=by simp [B,A,←pow_two,sq_sqrt (cpos q).le];ring
 have H:0<B 0:=by rw [S];exact mul_pos (by norm_num) (cpos q)
 have Q:=continuousAt_const.div C H.ne' (f:=fun _:ℝ=>c q*minkNorm p-q^2*(p 1)^2)
 -- Regular positive chart and exact rationalized quotient
 have M:Tendsto (fun t:ℝ=>(c q*minkNorm p-q^2*(p 1)^2)/B t) (𝓝[≠] 0)
     (𝓝 ((minkNorm p-q^2*(p 1)^2/c q)/2)):=by
  have T:=Q.continuousWithinAt.tendsto (s:={0}ᶜ)
  change Tendsto (fun t:ℝ=>(c q*minkNorm p-q^2*(p 1)^2)/B t) (𝓝[≠] 0) (𝓝 ((c q*minkNorm p-q^2*(p 1)^2)/B 0)) at T
  rw [S,show (c q*minkNorm p-q^2*(p 1)^2)/(2*c q)=
     (minkNorm p-q^2*(p 1)^2/c q)/2 by field_simp [(cpos q).ne'] <;>ring] at T
  exact T
 apply M.congr'
 have E:∀ᶠ t in 𝓝 (0:ℝ),0<A q t p:=
   continuousAt_const.eventually_lt D (by simpa [A] using cpos q)
 have F:∀ᶠ t in 𝓝 (0:ℝ),0<B t:=continuousAt_const.eventually_lt C H
 filter_upwards [self_mem_nhdsWithin,E.filter_mono nhdsWithin_le_nhds,F.filter_mono nhdsWithin_le_nhds] with t ht a b
 have nz:t≠0:=ht
 have K:=exact_remainder q t p a.le
 change (dbiwz q t p-1)*B t=_ at K
 apply (div_eq_div_iff b.ne' (pow_ne_zero _ nz)).2
 linarith only [K]
#print axioms original_det
#print axioms actual_graph_quadratic
end AdS5CFT4.SUSY.RankGraphNormal
