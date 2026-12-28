import AdS5CFT4.Moduli.LLMConvolutionJets

/-! Noncircular half-BPS bulk data: the observable given by the original
plane Lebesgue integral satisfies the actual LLM second-order PDE as a
classical field up to two pointwise derivatives at every y>0. -/
noncomputable section
namespace AdS5CFT4.Moduli.LLM
open Real Metric Set Filter MeasureTheory
open scoped Topology
def zline(D:Set ℂ)(u v y a b c t:ℝ):ℝ:=zfield D ⟨shift u a t,shift v b t⟩ (shift y c t)
def along(D:Set ℂ)(F:Space3→ℝ)(u v y a b c t:ℝ):ℝ:=∫p in D,F (track u v y a b c t p)
theorem zline_repr {D:Set ℂ}(hd:MeasurableSet D)(u v y a b c:ℝ):
    zline D u v y a b c=fun s↦1/2-along D g0 u v y a b c s:=by
  funext s;rw [zline,zfield,filling_original hd];congr 1
  apply integral_congr_ae;filter_upwards with p
  rw [K_components];simp only [g0,track,shift,Complex.sub_re,Complex.sub_im];congr 1 <;>ring
theorem true_scalar_derivatives {D:Set ℂ}{R:ℝ}(hD:MeasurableSet D)(bd:D⊆closedBall (0:ℂ) R)
    (u v y a b c t:ℝ)(hy:0<shift y c t):
    deriv (zline D u v y a b c) t= -along D (g1 a b c) u v y a b c t ∧
    deriv (deriv (zline D u v y a b c)) t= -along D (g2 a b c) u v y a b c t:=by
  rw [zline_repr hD]
  have j(s:ℝ)(hs:0<shift y c s):
      deriv (fun z↦1/2-along D g0 u v y a b c z) s= -along D (g1 a b c) u v y a b c s:=
    ((scalar_jets hD bd u v y a b c s hs).1.const_sub (1/2:ℝ)).deriv
  have slope:Continuous (shift y c):=by unfold shift;fun_prop
  have nh:{s|0<shift y c s}∈𝓝 t:=(isOpen_lt continuous_const slope).mem_nhds hy
  have eq:deriv (fun s↦1/2-along D g0 u v y a b c s)=ᶠ[𝓝 t]fun s↦ -along D (g1 a b c) u v y a b c s:=
    by filter_upwards [nh] with s hs using j s hs
  exact ⟨j t hy,eq.deriv_eq.trans ((scalar_jets hD bd u v y a b c t hy).2.neg.deriv)⟩
def coeff (g:Space3→ℝ)(u v y:ℝ)(p:ℂ):ℝ:=g (u-p.re,v-p.im,y)
theorem bounded_coeff {D:Set ℂ}{R:ℝ}(bd:D⊆closedBall (0:ℂ) R){y:ℝ}(hy:0<y)(u v:ℝ)
    {g:Space3→ℝ}(h:ContinuousOn g upper):IntegrableOn (coeff g u v y) D:=by
  have ins:Continuous (fun p:ℂ↦(u-p.re,v-p.im,y)):=by fun_prop
  exact ((h.comp ins.continuousOn (fun _ _↦hy)).integrableOn_compact (isCompact_closedBall (0:ℂ) R)).mono_set bd
theorem actual_droplet_PDE {D:Set ℂ}{R:ℝ}(hD:MeasurableSet D)(bd:D⊆closedBall (0:ℂ) R)
    (u v:ℝ){y:ℝ}(hy:0<y):
    deriv (deriv (zline D u v y 1 0 0)) 0+deriv (deriv (zline D u v y 0 1 0)) 0+
    deriv (deriv (zline D u v y 0 0 1)) 0-deriv (zline D u v y 0 0 1) 0/y=0:=by
  have P(a b c:ℝ):0<shift y c 0:=by simpa [shift] using hy
  have X:=true_scalar_derivatives hD bd u v y 1 0 0 0 (P 1 0 0)
  have W:=true_scalar_derivatives hD bd u v y 0 1 0 0 (P 0 1 0)
  have Y:=true_scalar_derivatives hD bd u v y 0 0 1 0 (P 0 0 1)
  have e(g:Space3→ℝ)(a b c:ℝ):along D g u v y a b c 0=∫p in D,coeff g u v y p:=by simp [along,coeff,track,shift]
  let F:=fun a b c↦coeff (g2 a b c) u v y
  let G:=coeff (g1 0 0 1) u v y
  have fi(a b c:ℝ):IntegrableOn (F a b c) D:=bounded_coeff bd hy u v (g_cont a b c).2.2
  have gi:IntegrableOn G D:=bounded_coeff bd hy u v (g_cont 0 0 1).2.1
  have proof:(∫p in D,F 1 0 0 p+F 0 1 0 p+F 0 0 1 p-G p/y)=0:=by
    rw [show (fun p↦F 1 0 0 p+F 0 1 0 p+F 0 0 1 p-G p/y)=(fun _:ℂ↦0) by
      funext p;exact physical_PDE (u-p.re) (v-p.im) hy,integral_zero]
  rw [integral_sub (f:=fun p↦F 1 0 0 p+F 0 1 0 p+F 0 0 1 p) (g:=fun p↦G p/y) (((fi 1 0 0).add (fi 0 1 0)).add (fi 0 0 1)) (gi.div_const y),
      integral_add (f:=fun p↦F 1 0 0 p+F 0 1 0 p) (g:=F 0 0 1) ((fi 1 0 0).add (fi 0 1 0)) (fi 0 0 1),integral_add (fi 1 0 0) (fi 0 1 0),integral_div] at proof
  rw [X.2,W.2,Y.2,Y.1];simp only [e,neg_div]
  change -(∫p in D,F 1 0 0 p)+ -(∫p in D,F 0 1 0 p)+ -(∫p in D,F 0 0 1 p)- -((∫p in D,G p)/y)=0
  linarith only [proof]
#print axioms actual_droplet_PDE
end AdS5CFT4.Moduli.LLM
