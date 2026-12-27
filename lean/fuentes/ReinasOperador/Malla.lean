import ReinasOperador.EnunciadosMalla
import ReinasOperador.Producto
import ReinasOperador.Pares
import ReinasOperador.Medida
import ReinasOperador.HilbertIntegral
import ReinasOperador.Dominio
import ReinasOperador.IntegracionReal
import ReinasGanancia.InversaCeldas

namespace ReinasOperador
open Set ReinasTaylor ReinasGanancia MeasureTheory

theorem mallaHJ : LeyMallaHJ := by
  intro E _ _ N R M T n hn sec dat med
  obtain ⟨hm,ht,hjt,cut⟩ := dat
  have hL : 0 ≤ precioHJ M T := by unfold precioHJ; positivity
  refine mallaCeldas N (lineaFis (hn:=hn)) sec (by positivity) (tamFisico n hn)
     ht hL (mul_nonneg hm ht) (show (0:ℝ) ≤ 50 by norm_num) (fun i j => hjt _ _) ?_
  intro i j
  obtain ⟨hc,hp,ha⟩ := cut (lineaFis i) (lineaFis j)
  exact celdasDominio n hn hc hp ha hL (med _ _)

theorem mediaHJ : LeyMediaHJ := by
  intro E _ _ N R sec emp n hn x y
  have rep := (caras N sec).2.1 y
  obtain ⟨hfi,eq⟩ := emp.par x _ _ rep
  obtain ⟨h1,h2⟩ := integralTab _ hfi
  apply integracionReal n hn
  · intro j
    unfold parHJ
    simpa only [finHoja,parHJ,N.simH x] using h1 j
  · rw [eq,h2]
    simp only [finHoja,parHJ,N.simH x]

theorem mallaFisica : LeyMallaFisica := by
  intro E _ _ _ P c K R δ hp d
  obtain ⟨N,he,hc,hq,hk,hl⟩ := nucleoHilbert (Hfis P) c K (simetria P) d.adj d.pos d.energia
  have sec : Secciones N R := by
    unfold Secciones
    rw [he,hc,hq,hk]
    exact ⟨d.resta,d.fila,d.accion⟩
  have em : Empareja N R tab := by
    constructor
    · rw [he]; exact d.integrable
    · rw [he,hq,hc]; exact d.par
  obtain ⟨M,hM⟩ := controlH hp
  have hm := hM.1
  have hh : ∀ x y, |N.H x y| ≤ M := by rw [he]; exact hM.2.1
  letI : IsFiniteMeasure tab := ⟨by rw [masaTab.1]; norm_num⟩
  have hcol := cotaIntegral N tab sec hq em hh masaTab.2.total
    (show 0 ≤ 3*M by positivity) (by nlinarith [sq_nonneg M])
  have est := correccionHilbert N sec hq d.pos hm (show 0 ≤ 3*M by positivity) hl hh hcol
  have hv := variacionFisicaCon saltoH N tab em he hM masaTab.2
  refine ⟨N,M,he,hc,hq,hk,hM,?_⟩
  intro T n hn
  exact mallaHJ N n hn sec (productoHJ N he hM d.pos (by positivity) est hv)
    (mediaHJ N sec em n hn)

end ReinasOperador
