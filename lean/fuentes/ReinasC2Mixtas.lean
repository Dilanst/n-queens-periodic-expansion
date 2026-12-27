import ReinasC2Mixtas.Rango
import ReinasC2Mixtas.Marca
import ReinasC2Mixtas.Nudo
import ReinasC2Mixtas.Transporte

/-! Artículo 6, apéndice C. La combinación mixta de la primera traza.
Toda la comparación se hace en la raíz física con los mismos pesos. -/
namespace ReinasC2Mixtas
open ReinasC2Cierre.Pares (tabla)
open ReinasC2Cierre.Jacobi (E d dA dosSitios tres)
open ReinasC2Cierre.Celdas (clave familia esLinea cuatroFamilias leeCampo)
open ReinasCoste (Fam lineaC Tipo fc_plano_sum fc_plano_const fc_plano_mul)
open Finset Filter Topology ReinasConjunto ReinasFila ReinasFila.Fisico
open ReinasTrayecto ReinasEnergia ReinasOperador ReinasGanancia
open ReinasRecorte hiding masa
open ReinasTasas ReinasPuente ReinasInserta ReinasEstabilidad ReinasMascara ReinasTramo
open ReinasExtraccion hiding Linea
open ReinasCorrespondencia ReinasUnica ReinasComponentes
open ReinasDiscos hiding interiorT
open ReinasMetas ReinasMetas.Malla ReinasDoble.Inversa ReinasPaso ReinasAnaliticas
open ReinasTaylor hiding Cortes
open ReinasExistencia hiding masa
open ReinasRefina ReinasRefina.Centros ReinasDoble.Reduccion ReinasDoble.Cubo
open ReinasTriple.Malla
open ReinasC2Mixtas.Transporte ReinasC2Mixtas.Puertos
open ReinasC2Cierre ReinasC2Articulo ReinasDiscrepancia ReinasMomentos
open ReinasC2Cierre.Trazas (valorDos)
open ReinasFibras.Malla (contacto)
open scoped Classical Matrix
noncomputable section
set_option maxHeartbeats 2800000
set_option maxRecDepth 2400


theorem pesoAxial (F M : Fam) (h : M = .R ∨ M = .C) (n : ℕ) :
    cargaFis n (fun l => ReinasCoste.proyFis n l l) F M =
      (n:ℝ) * Marca.carga (tabla n) F M := by
  unfold cargaFis Marca.carga
  congr 1
  refine sum_congr rfl fun e _ => ?_
  congr 1
  refine sum_congr rfl fun j _ => ?_
  rw [Ternas.Terna.simetria n (M,j),mul_comm]
  have hp : ReinasCoste.proyFis n (M,j) (M,j) = 1 / (2 * (n:ℝ)) := by
    rcases h with rfl|rfl <;> simp [ReinasCoste.proyFis,ReinasCoste.signoAx]
  exact congrArg (fun z : ℝ => z * (tabla n).d (lineaC n F e) (M,j)) hp

theorem marcaPlana :
    ∃ s : ℝ, ReinasExistencia.Plano (fun n => ∑ i, E n i i * dA n i) s := by
  refine Transporte.limite (fun n i => E n i i) (fun n l => ReinasCoste.proyFis n l l)
    (fun _ _ i => Transporte.proyector i) ?_
  intro F M
  by_cases h : M = .R ∨ M = .C
  · obtain ⟨s,hs⟩ := Marca.porFamilia F M h
    exact ⟨s,cambiaPlano (Eventually.of_forall fun n => (pesoAxial F M h n).symm) hs⟩
  · refine ⟨0,cambiaPlano ?_ (fc_plano_const 0)⟩
    filter_upwards with n
    cases M <;> simp [cargaFis,ReinasCoste.proyFis,ReinasCoste.signoAx] at h ⊢

theorem nudoPlano :
    ∃ s : ℝ, ReinasExistencia.Plano (fun n => ∑ i, d n i i * dA n i) s := by
  exact Transporte.limite (fun n i => d n i i) (fun n l => (tabla n).d l l)
    (fun hn hq i => leeCampo hn hq i i) (fun F M => Nudo.porFamilia F M)

theorem porCodigo (t : Tipo) (p : Codigo) :
    ∃ s : ℝ, ReinasExistencia.Plano (Puertos.suma t p) s := by
  by_cases hr : repetido p
  · refine ⟨0,cambiaPlano ?_ (fc_plano_const 0)⟩
    filter_upwards with n
    simp only [Puertos.suma,if_pos hr]
  · rcases p with ⟨f,g,h,l⟩
    have hd : ¬ (f = g ∨ h = f ∨ h = g) := hr
    have hf : f ≠ g := fun e => hd (.inl e)
    have hf' : f ≠ h := fun e => hd (.inr (.inl e.symm))
    have hg : g ≠ h := fun e => hd (.inr (.inr e.symm))
    by_cases he : t = .identidad → h = l
    · let a : Ternas.Terna := ⟨f,g,h,l,t,hf,hf',hg,he⟩
      obtain ⟨s,hs⟩ := a.plano a.rangoExacto
      refine ⟨s,cambiaPlano ?_ hs⟩
      filter_upwards with n
      rw [Puertos.suma,if_neg hr]
    · push_neg at he
      obtain ⟨rfl,hne⟩ := he
      refine ⟨0,cambiaPlano ?_ (fc_plano_const 0)⟩
      filter_upwards with n
      simp only [Puertos.suma,if_neg hr,incompatibles h l hne]

theorem ternasPlanas (t : Tipo) :
    ∃ s : ℝ, ReinasExistencia.Plano (fun n => 3*(n:ℝ)*dosSitios (matriz t n)) s := by
  obtain ⟨s,hs⟩ := sumaPlana (Puertos.suma t) (porCodigo t)
  refine ⟨3*s,cambiaPlano ?_ (fc_plano_mul (fc_plano_const 3) hs)⟩
  filter_upwards [puntoEnRaiz,eventually_gt_atTop 0] with n hq hn
  rw [← registro hn hq t,mul_assoc]

theorem cuatro :
    ∃ a b c e : ℝ,
      ReinasExistencia.Plano (fun n => ∑ i, E n i i * dA n i) a ∧
      ReinasExistencia.Plano (fun n => ∑ i, d n i i * dA n i) b ∧
      ReinasExistencia.Plano (fun n => tres n (baseV n)) c ∧
      ReinasExistencia.Plano (fun n => tres n (dA n)) e := by
  obtain ⟨a,ha⟩ := marcaPlana
  obtain ⟨b,hb⟩ := nudoPlano
  obtain ⟨c,hc⟩ := ternasPlanas .identidad
  obtain ⟨e,he⟩ := ternasPlanas .campo
  exact ⟨a,b,c,e,ha,hb,
    cambiaPlano (Eventually.of_forall fun n => (Jacobi.ternas (n:=n)).1.symm) hc,
    cambiaPlano (Eventually.of_forall fun n => (Jacobi.ternas (n:=n)).2.symm) he⟩

theorem mixtaPlana :
    ∃ s : ℝ, ReinasExistencia.Plano mixtas s := by
  obtain ⟨a,b,c,e,ha,hb,hc,he⟩ := cuatro
  have h := ReinasCoste.fc_plano_add (ReinasCoste.fc_plano_sub hb ha)
    (fc_plano_mul (fc_plano_const (1/2)) (ReinasCoste.fc_plano_sub hc he))
  refine ⟨b-a+1/2*(c-e),cambiaPlano ?_ h⟩
  filter_upwards with n
  unfold mixtas
  ring

theorem limiteFirmado :
    ∃ s : ℝ, Tendsto (fun n : ℕ => (n:ℝ)*(mixtas n-s)) atTop (𝓝 0) := by
  obtain ⟨s,hs⟩ := mixtaPlana
  exact ⟨s,(ReinasCoste.fc_plano_iff _ _).mp hs⟩

theorem contactoCero : Tendsto contacto atTop (𝓝 0) :=
  cuatroIff.mp mixtaPlana

theorem comparacionC1 : ReinasC2Articulo.Comparacion Primera.valorUno valorDos :=
  Primera.criterio.mpr contactoCero

/-- Las dos hipótesis de transferencia quedan visibles en E. -/
theorem segundoConTransferencia (hi : ReinasC2Cierre.Inserciones.condicion)
    (ha : ReinasC2Cierre.Llegada) :
    ∃ u v : ℝ, Segundo.B u v ∧
      ConcluyeDos predictorCanonico (Primera.valorUno+u) (valorDos+v) :=
  ReinasC2Cierre.segundo hi ha mixtaPlana

theorem segundoDesdeT (ht : Corte.T) {u v : ℝ} (hb : Segundo.B u v) :
    ConcluyeDos predictorCanonico (Primera.valorUno+u) (valorDos+v) := by
  simpa only [add_zero] using (valorIff ht hb 0).mpr contactoCero

/-- Las constantes de la malla son independientes de la entrada T. -/
theorem constantesAntesDeT :
    ∃ u v : ℝ, Segundo.B u v ∧
      (Corte.T → ConcluyeDos predictorCanonico (Primera.valorUno+u) (valorDos+v)) := by
  obtain ⟨u,v,hb⟩ := Segundo.mallaFisica
  exact ⟨u,v,hb,fun ht => segundoDesdeT ht hb⟩

end
end ReinasC2Mixtas
