import ReinasNexos.Abiertas
import ReinasNexos.Catalogo

namespace ReinasNexos.Resta
open ReinasEmpareja
open Finset Filter Topology ReinasConjunto ReinasFila ReinasFila.Fisico ReinasTasas
open ReinasTrayecto hiding accion soporte
open ReinasMascara ReinasEnergia ReinasEstabilidad ReinasExistencia
open ReinasPaso ReinasGanancia ReinasOperador ReinasAnaliticas ReinasPuente ReinasMomentos
open ReinasDiscrepancia ReinasTramo ReinasRecorte ReinasInserta
open ReinasExtraccion ReinasCorrespondencia ReinasUnica ReinasComponentes ReinasDiscos
open ReinasMetas.Exterior
open ReinasDoble.Equilibrio (filasC bordesComunes)
open ReinasRefina
open ReinasMetas.Puertos (PendientePositivo)
open ReinasFibras.Insercion ReinasFibras.Tubo ReinasUnica.Bloques ReinasMarca ReinasFirmada
open scoped Classical
noncomputable section
set_option maxHeartbeats 4000000
set_option maxRecDepth 1800

variable {n t j s J p : ℕ} {L R C D : Finset ℕ} {B b K r δ : ℝ} {U : Atomos}
    {w F : Finset ℕ → ℂ → ℂ}



variable {γ A : ℝ}


open ReinasRamas

open Balance (motor pares)



open ReinasCoste (Diagrama Tablero sumasFinitas)
variable {T : Tablero} {X : Campos T} {E : Etiquetas X}

def direccion (d : Diagrama) := (d.fam 0,d.fam 1)
def sinSitio (T : Tablero) := (sumasFinitas 1 T).1.choose.filter (fun d => d.q = 0)
def familias (T : Tablero) := (sinSitio T).image direccion

def resto (E : Etiquetas X) (d : Diagrama) :=
  ∑ i ∈ (redAbierta X d).claves with
    grados (fichasRed E) d i = (2,1) ∧ ¬(d.q = 0 ∧ Cadenas.Paralelas (fichasRed E d i)) ∧
    DosSitios.sinExceso (fichasRed E d i) ∧ Catalogo.soporte (fichasRed E d i),
    (redAbierta X d).peso i

theorem parte (h : Vacio.SinVuelta E) (d : Diagrama) (hv : d.Valido) (hc : d.Conexo) :
    porGrados (redAbierta X d) (grados (fichasRed E) d) 2 1 =
      (if d.q = 0 then Abiertas.sector E d else 0) + resto E d := by
  let I := (redAbierta X d).claves.filter fun i => grados (fichasRed E) d i = (2,1)
  let P := fun i => d.q = 0 ∧ Cadenas.Paralelas (fichasRed E d i)
  change ∑ i ∈ I, (redAbierta X d).peso i = _
  rw [← sum_filter_add_sum_filter_not I P]
  congr 1
  · unfold I P Abiertas.sector
    by_cases hq : d.q = 0 <;> simp [filter_filter,hq]
  unfold resto I P
  rw [filter_filter]
  symm
  refine sum_subset (fun i hi => ?_) ?_
  · obtain ⟨ha,hb,hc',_⟩ := mem_filter.mp hi
    exact mem_filter.mpr ⟨ha,hb,hc'⟩
  intro i hi hn
  obtain ⟨ha,hb,hc'⟩ := mem_filter.mp hi
  by_contra hp
  exact hn (mem_filter.mpr ⟨ha,hb,hc',DosSitios.soporta h hv hc i hb hp,
    (Catalogo.coste h hv hc i hb hp).2⟩)

theorem particion (h : Vacio.SinVuelta E) :
    Catalogo.suma E (sumasFinitas 1 T).1.choose =
      (∑ fg ∈ familias T, ∑ d ∈ Abiertas.diagramas fg.1 fg.2 T, Abiertas.sector E d) +
      ∑ d ∈ (sumasFinitas 1 T).1.choose, resto E d := by
  have hs : ∀ d ∈ (sumasFinitas 1 T).1.choose, d.Valido ∧ d.Conexo := by
    intro d hd
    obtain ⟨hv,hc,_,_⟩ := ((sumasFinitas 1 T).1.choose_spec.1 d).mp hd
    exact ⟨hv,hc⟩
  have he : (∑ fg ∈ familias T, ∑ d ∈ Abiertas.diagramas fg.1 fg.2 T, Abiertas.sector E d) =
      ∑ d ∈ sinSitio T, Abiertas.sector E d := by
    refine Eq.trans ?_ (sum_fiberwise_of_maps_to (g:=direccion) (t:=familias T)
      (fun d hd => mem_image_of_mem direccion hd) (Abiertas.sector E))
    refine sum_congr rfl fun fg _ => sum_congr ?_ fun _ _ => rfl
    rcases fg with ⟨f,g⟩
    ext d
    simp only [Abiertas.diagramas,sinSitio,mem_filter,direccion,Prod.mk.injEq,and_assoc]
  rw [he,← Catalogo.conserva h _ hs,← DosSitios.exacta h _ hs]
  unfold redes sinSitio
  rw [sum_filter,← sum_add_distrib]
  exact sum_congr rfl fun d hd => parte h d (hs d hd).1 (hs d hd).2

def lineas (Y : DatosRama n s J p b B K r D L R C w) :=
  let M := motor Y
  let H := Cuadrado.H n (catalogo n D) L (viva L Y.x)
  ∑ fg ∈ familias M.T, ∑ a ∈ M.T.lineas fg.1, ∑ c ∈ M.T.lineas fg.2,
    (dTorres (soporte n R) (soporte n C) s (fg.1,a) (fg.2,c) : ℂ) *
      ((2*r:ℝ):ℂ)^2 * H (fg.1,a) (fg.2,c)^2

def vacio (Y : DatosRama n s J p b B K r D L R C w) :=
  let M := motor Y
  (s:ℂ) * (lineas Y + ∑ d ∈ (sumasFinitas 1 M.T).1.choose, resto M.etiquetas d)

theorem fisica (Y : DatosRama n s J p b B K r D L R C w) (h : 0 < ordenInsercion J n) :
    Catalogo.vacio (motor Y) = vacio Y := by
  dsimp only [Catalogo.vacio,vacio,lineas]
  rw [particion (Vacio.sinVuelta Y)]
  refine congrArg (fun x : ℂ => (s:ℂ)*x) ?_
  refine congrArg (fun x : ℂ => x + ∑ d ∈ (sumasFinitas 1 (motor Y).T).1.choose,
    resto (motor Y).etiquetas d)
    ?_
  exact sum_congr rfl fun fg _ => Abiertas.fisica fg.1 fg.2 Y h

end
end ReinasNexos.Resta
